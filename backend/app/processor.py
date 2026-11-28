from __future__ import annotations

import difflib
import io
import json
import logging
import re
import shutil
from dataclasses import dataclass, field

import fitz

from . import photo, signature

logger = logging.getLogger("cv-privacy")
logging.basicConfig(level=logging.INFO, format="%(levelname)s %(message)s")

# Selectable agency watermarks (key -> text printed diagonally on every page).
WATERMARKS = {
    "space_consultant": {"label": "Space Consultant – 9891417909",
                         "text": "Space Consultant Ph.9891417909", "suffix": "Space_Consultant"},
    "first_employer": {"label": "FirstEmployer – 8882968815",
                       "text": "FirstEmployer Ph.8882968815", "suffix": "FirstEmployer"},
}
DEFAULT_WATERMARK = "space_consultant"
WATERMARK = WATERMARKS[DEFAULT_WATERMARK]["text"]      # kept for backwards compatibility


def resolve_watermark(key: str | None) -> dict:
    key = (key or DEFAULT_WATERMARK).strip().lower()
    if key not in WATERMARKS:
        raise DetectionError("BAD_WATERMARK", "Please choose a valid watermark from the list.")
    return {"key": key, **WATERMARKS[key]}

TITLE_RE = re.compile(r"^(DR|MR|MRS|MS|PROF)\.?\s*$", re.I)

# Deliberately broad phone detection. A value is accepted as a phone only
# after normalization to a plausible 10-digit Indian/international number.
PHONE_RE = re.compile(
    r"(?<!\d)(?:\+?\d{1,3}[\s().-]*)?(?:\d[\s().-]*){9,13}\d(?!\d)"
)
EMAIL_RE = re.compile(
    r"(?i)(?<![\w.+-])[\w.+-]+@[\w-]+(?:\.[\w-]+)+(?![\w.-])"
)

NAME_LABEL_RE = re.compile(
    # "Full Name :", "Candidate Name -", "Name of Candidate" may stand alone on a line (value follows below);
    # a bare "Name" needs ":" / "-" - otherwise the table header "Name of the College" would match.
    r"^\s*(?:(?:candidate(?:['’]s)?\s+name|applicant(?:['’]s)?\s+name|full\s+name|"
    r"name\s+of\s+(?:the\s+)?(?:candidate|applicant))\s*(?:[:\-–—]|$)|name\s*[:\-–—])\s*(.*)$", re.I
)
PHONE_LABEL_RE = re.compile(
    r"^\s*(?:mobile|phone|telephone|contact|contact\s+no|contact\s+number|"
    r"phone\s+no|phone\s+number|mobile\s+no|mobile\s+number|"
    r"m(?=\s*(?:[:\-–—])))\.?\s*(?:number|no\.?)?\s*(?:[:\-–—])?\s*(.*)$", re.I
)
PLACE_LABEL_RE = re.compile(
    r"^\s*(?:place|residence|residing\s+at)\s*(?:[:\-–—])\s*(.*)$", re.I
)
LOCATION_LABEL_RE = re.compile(
    r"^\s*(?:location|current\s+location|present\s+location|city|address\s*/\s*location)\s*(?:[:\-–—])?\s*(.*)$", re.I
)
EMAIL_LABEL_RE = re.compile(
    r"^\s*(?:e[-\s]?mail|email\s+id|email\s+i['’]?d)\s*(?:[:\-–—])?\s*(.*)$", re.I
)
ADDRESS_LABEL_RE = re.compile(
    r"^\s*(?:address(?:\s*\.?\s*(?:no|number)\s*\d*)?|address\s+for\s+(?:correspondence|communication)|"
    r"(?:permanent|current|present|residential|resident|contact|correspondence|postal|mailing|communication|"
    r"local|home|house|personal)\s+address(?:\s*\.?\s*(?:no|number)\s*\d*)?|"
    r"residence|residential\s+location)\s*(?:[:\-–—])?\s*(.*)$", re.I
)
DOB_LABEL_RE = re.compile(
    r"^\s*(?:date\s+of\s+birth|dob)\s*(?:[:\-–—])?\s*(.*)$", re.I
)
ADDRESS_HEURISTIC_RE = re.compile(
    r"(?i)(?:\b(?:house\s*(?:no|number)?|h\.\s*no\.?|flat\s*(?:no|number)?|"
    r"plot\s*(?:no|number)?|near|district|distt?\.?|pin(?:\s*code)?|pincode|"
    r"post\s+office|village|tehsil)\b[^,;\n]{0,80}|"
    r"\b(?-i:[A-Z0-9])[A-Za-z0-9.-]*\s+(?:road|street|lane|nagar|colony|sector)\b(?![-\w])[^,;\n]{0,60})"
)

REG_LABEL_RE = re.compile(
    r"^\s*(?:registration(?:\s+number|\s+no\.?)?|reg\.?\s*(?:no|number)?|"
    r"medical\s+(?:council\s+)?registration|state\s+medical\s+council|"
    r"mci\s*/?\s*nmc\s+registration|isa\s*(?:number|no\.?)?|"
    r"professional\s+registration|license(?:\s+number|\s+no\.?)?)\b"
    r"\s*(?:[:\-–—])?\s*(.*)$", re.I
)

# Registration IDs are redacted even when the label/value occur inline.
REG_INLINE_RE = re.compile(
    r"(?i)\b(?:ISA\s*(?:No|Number)?\b|Registration\s*(?:No|Number)?\b|"
    r"Reg\.\s*(?:No|Number)?\b|Medical\s+(?:Council\s+)?Registration\b|"
    r"State\s+Medical\s+Council\b|MCI\s*/?\s*NMC\s+Registration\b|"
    r"Professional\s+Registration\b|License\s*(?:No|Number)?\b)"
    r"\s*[:\-–—]?\s*[A-Z0-9][A-Z0-9./\- ]{2,35}"
)

# --- Professional / government IDs: any wording, any line, all pages ------------------
_ID = r"(?:[A-Z]{1,6}[\s\-/.]*)?\d{3,}(?:[/\-]\d+)*[A-Z]?"
_REGWORD = r"(?:Regd?|Regn|Registration|Registered|Reg)"
# A registration id: letter-prefixed ("HN 26086", "MP-49000"), 5+ digits ("85778", "2022063752") or
# slash-separated ("MH/2012/045678"). A bare 3-4 digit number is usually a year, so it is NOT accepted here.
_ID_STRICT = (r"(?:(?-i:[A-Z]{1,6})[\s\-/.]*\d{3,}(?:[/\-]\d+)*[A-Z]?|\d{5,}(?:[/\-]\d+)*[A-Z]?|"
              r"\d{2,4}[/\-]\d{2,}(?:[/\-]\d+)*)")
_COUNCIL_ABBR = r"(?-i:DMC|MMC|KMC|TNMC|APMC|TSMC|HMC|RMC|PMC|WBMC|UPMC|MPMC|CGMC|JKMC|OMC|MCI|NMC|NMR|SMC)"
REG_EXTRA_RES = [
    # "Delhi Medical Council (DMC)- 85778", "Medical Council of India, 12345", "Haryana Medical Council: HN 26086"
    # With an explicit "Reg. No." label any id is accepted; without one only a real id shape (never a bare year).
    re.compile(r"(?i)\b(?:[A-Za-z]+\s+){0,2}(?:Medical|Dental|Nursing|Pharmacy|State)\s+Council(?:\s+of\s+[A-Za-z]+)?"
               r"(?:\s*\(\s*[A-Za-z]{2,10}\s*\))?"
               r"(?:[\s,;:|\-–—.]*" + _REGWORD + r"\.?\s*(?:No\.?|Number|Num|#)?\s*[:\-–—.]?\s*" + _ID +
               r"|[\s,;:|\-–—.]*" + _ID_STRICT + r")"),
    # "DMC-85778", "DMC 85778", "MCI Reg No 12345", "TNMC: 98765"
    re.compile(r"(?i)\b" + _COUNCIL_ABBR + r"\b\s*[:\-–—#.]?\s*"
               r"(?:" + _REGWORD + r"\.?\s*(?:No\.?|Number|Num|#)?\s*[:\-–—#.]?\s*)?" + _ID_STRICT),
    # "Regd. No. HN 26086", "Registration No: 12345", "Reg No - MH/2012/1234"
    re.compile(r"(?i)\b(?:Regd?|Regn|Registration|Reg)\.?\s*(?:No\.?|Number|Num|#)\s*[:\-–—.]?\s*" + _ID),
    # "Registration: 12345" (colon form)
    re.compile(r"(?i)\b(?:Regd?|Regn|Registration)\.?\s*[:\-–—]\s*" + _ID),
    # "NMC UID 12345", "MCI No: 54321", "NMR 12345"
    re.compile(r"\b(?-i:NMC|MCI|NMR|SMC|UID)\s*(?i:UID|ID|Reg(?:istration)?\.?|No\.?|Number|#)\s*[:\-–—#.]?\s*" + _ID),
    re.compile(r"\b(?-i:NMC|MCI|NMR|SMC)\s*[:\-–—#.]?\s*" + _ID_STRICT),
    # Government identity numbers
    re.compile(r"\b[A-Z]{5}\d{4}[A-Z]\b"),                                                  # PAN
    re.compile(r"\b\d{4}\s\d{4}\s\d{4}\b"),                                                 # Aadhaar 4-4-4
    re.compile(r"(?i)\b(?:Aadhaar|Aadhar|Adhar)\s*(?:No\.?|Number|Card)?\s*[:\-–—#]?\s*\d[\d\s]{9,14}\d"),
    re.compile(r"(?i)\bPassport\s*(?:No\.?|Number)?\s*[:\-–—#]?\s*[A-Z]\d{7}\b"),
    re.compile(r"(?i)\b(?:Driving\s+Licen[cs]e|DL)\s*(?:No\.?|Number)?\s*[:\-–—#]?\s*[A-Z0-9][A-Z0-9\-/ ]{7,18}"),
    re.compile(r"(?i)\b(?:Voter\s*ID|EPIC)\s*(?:No\.?|Number|Card)?\s*[:\-–—#]?\s*[A-Z]{3}\d{7}"),
    re.compile(r"(?i)\b(?:UAN|PF\s*(?:No|Number)|ESIC?\s*(?:No|Number))\.?\s*[:\-–—#]?\s*\d{8,14}"),
]
# --- Family details (father / mother / spouse ...) -------------------------------------------
FAMILY_LABEL_RE = re.compile(
    r"(?i)^\s*(?:father|mother|parents?|guardian|spouse|husband|wife|fathers?\s*/\s*husband(?:s)?)"
    r"(?:['’]s)?\s*(?:full\s+)?(?:name|occupation|profession|details?|designation|contact(?:\s+(?:no\.?|number))?)?"
    r"\s*(?:/\s*guardian)?\s*[:\-–—]\s*"
)
MARITAL_LABEL_RE = re.compile(r"(?i)^\s*marital\s+status\s*[:\-–—]\s*")
SPOUSE_WORD_RE = re.compile(r"(?i)^(?:spouse|husband|wife)(?:['’]s)?[,.;:]?$")
RELATION_INLINE_RE = re.compile(
    r"(?i)\b(?:s/o|d/o|w/o|h/o|c/o)\.?\s+(?:(?:dr|mr|mrs|ms|late|shri|smt|sri)\.?\s+)*"
    r"(?-i:[A-Z][A-Za-z.'’-]+(?:\s+[A-Z][A-Za-z.'’-]+){0,3})"       # Capitalised words only
)
_ANY_LABEL_RE = re.compile(r"^\s*[A-Za-z][A-Za-z ./'’()&-]{1,34}\s*:\s*\S?")

# Registration written as a TABLE ROW: label cell (maybe wrapped: "Medical Council Registration" / "Number")
# and a value cell to its right ("MP 29443"), no colon anywhere.
REG_ROW_LABEL_RE = re.compile(
    r"(?i)^\s*(?:(?:state\s+)?medical\s+council(?:\s+registration)?|medical\s+registration|registration|"
    r"reg(?:d|n)?\.?|nmc|mci|licen[cs]e)(?:\s+(?:no\.?|number|num|id|uid))?\s*[:\-–—]?\s*$"
)
REG_WRAP_TAIL_RE = re.compile(r"(?i)^\s*(?:no\.?|number|num|id|uid)\s*[:\-–—]?\s*$")
REG_HEADING_VALUE_RE = re.compile(r"(?i)^(?:&|and\b|(?:details?|information|particulars|data)\b)")

# label at the end of a line, value on the next line
REG_LABEL_ONLY_RE = re.compile(r"(?i)\b(?:Regd?|Regn|Registration|Reg)\.?\s*(?:No\.?|Number|Num|#)\s*[:\-–—.]?\s*$")
REG_VALUE_ONLY_RE = re.compile(r"^\s*" + _ID + r"\s*$", re.I)

NAME_TAIL_NOISE = {"curriculum", "vitae", "page", "cv", "resume", "of", "biodata"}

# Degrees / credentials written after a name ("Dr. Sudesh Kumar MBBS, MS, MCh").
DEGREE_TOKENS = {
    "mbbs", "md", "ms", "mch", "dm", "dnb", "mnams", "frcs", "mrcs", "fics", "facs", "fcps", "mrcp", "frcp",
    "mrcog", "frcog", "dgo", "dch", "dortho", "dmrd", "ddvl", "bds", "mds", "bams", "bhms", "bpt", "mpt",
    "phd", "msc", "bsc", "mba", "mph", "mmed", "ficcm", "ficcm", "fnb", "mcps", "dip", "frcr", "mrcpch",
}

# DOB is personal information even when it is not labeled as "address/contact".
DOB_RE = re.compile(
    r"(?i)\b(?:date\s+of\s+birth|dob)\s*[:\-–—]?\s*"
    r"(?:\d{1,2}(?:st|nd|rd|th)?\s+)?"
    r"(?:jan(?:uary)?|feb(?:ruary)?|mar(?:ch)?|apr(?:il)?|may|"
    r"jun(?:e)?|jul(?:y)?|aug(?:ust)?|sep(?:tember)?|oct(?:ober)?|"
    r"nov(?:ember)?|dec(?:ember)?)?\s*"
    r"\d{1,2}(?:st|nd|rd|th)?[,\-/ ]+\d{2,4}\b"
)

class DetectionError(ValueError):
    """Raised when a CV cannot be processed automatically.

    `code` is machine readable, `missing` lists the fields the user can supply
    manually (name / mobile) and `hints` carries best guesses for the UI.
    """

    def __init__(self, code: str, message: str, missing=None, hints=None):
        super().__init__(message)
        self.code = code
        self.message = message
        self.missing = list(missing or [])
        self.hints = dict(hints or {})

    def as_detail(self) -> dict:
        return {"code": self.code, "message": self.message,
                "missing": self.missing, "hints": self.hints}


MAX_PAGES = 30

SOCIAL_RE = re.compile(
    r"(?i)(?:https?://)?(?:www\.)?(?:linkedin\.com|github\.com|facebook\.com|instagram\.com|"
    r"twitter\.com|x\.com|wa\.me|api\.whatsapp\.com|t\.me)/[^\s,;]+"
)

_CITIES = """
delhi new delhi noida greater noida gurgaon gurugram faridabad ghaziabad mumbai navi mumbai thane pune nagpur nashik
aurangabad solapur kolhapur bengaluru bangalore mysuru mysore mangaluru mangalore hubli belgaum belagavi chennai
coimbatore madurai salem tiruchirappalli trichy tirunelveli vellore hyderabad secunderabad warangal vijayawada
visakhapatnam vizag guntur tirupati kolkata howrah siliguri durgapur asansol kharagpur patna gaya muzaffarpur bhagalpur
ranchi jamshedpur dhanbad bokaro bhubaneswar cuttack rourkela puri raipur bhilai bilaspur durg bhopal indore gwalior
jabalpur ujjain sagar ahmedabad surat vadodara baroda rajkot bhavnagar jamnagar gandhinagar jaipur jodhpur udaipur kota
ajmer bikaner alwar bharatpur sikar lucknow kanpur varanasi banaras allahabad prayagraj agra meerut aligarh bareilly
moradabad gorakhpur mathura saharanpur jhansi dehradun haridwar rishikesh haldwani roorkee chandigarh mohali panchkula
ludhiana amritsar jalandhar patiala bathinda ambala karnal panipat rohtak hisar sonipat sonepat yamunanagar kurukshetra
shimla solan dharamshala jammu srinagar leh guwahati dibrugarh jorhat silchar shillong imphal aizawl kohima agartala
itanagar gangtok panaji margao goa kochi cochin thiruvananthapuram trivandrum kozhikode calicut thrissur kollam kannur
puducherry pondicherry port blair sri ganganagar
andhra arunachal assam bihar chhattisgarh gujarat haryana himachal jharkhand karnataka kerala madhya maharashtra manipur
meghalaya mizoram nagaland odisha orissa punjab rajasthan sikkim tamil telangana tripura uttar uttarakhand bengal
pradesh nadu ladakh lakshadweep andaman nicobar india dadra nagar haveli daman diu
west east north south central
""".split()
PLACE_WORDS = set(_CITIES)


@dataclass
class ProcessResult:
    pdf_bytes: bytes
    cv_code: str
    filename: str
    logs: dict
    report: dict = field(default_factory=dict)


def _is_id_token(tok: str) -> bool:
    """DOIs, PubMed/ISSN/ORCID ids and similar identifiers are digit-heavy but are not phone numbers:
    "10.1007/s43465-026-01915-x", "s43465-026-01915-x", "PMID:12345678", "ISSN-1234-5678"."""
    t = tok.strip(",;()[]<>\"'")
    if re.match(r"(?i)^(?:doi:?)?10\.\d{4,}/", t):
        return True
    core = re.sub(r"^[A-Za-z]+[:.\-]?(?=[\d+(])", "", t)            # "Mobile:8920680401" -> "8920680401"
    letters = re.findall(r"[A-Za-z]", core)
    if letters and len(re.findall(r"\d", core)) >= 6 and not re.fullmatch(r"(?i)\d[\d\s().+-]*(?:x\d+)?", core):
        return True
    return "/" in t and bool(letters)


def _match_in_id_token(text: str, m: re.Match) -> bool:
    a, b = m.span()
    while a > 0 and not text[a - 1].isspace():
        a -= 1
    while b < len(text) and not text[b].isspace():
        b += 1
    return _is_id_token(text[a:b])


def normalize_phone(value: str) -> str:
    value = " ".join(t for t in value.split() if not _is_id_token(t))
    digits = re.sub(r"\D", "", value)
    if digits.startswith("00"):
        digits = digits[2:]
    # Indian +91/91/0 and international numbers: retain the final 10 digits.
    if len(digits) >= 10:
        candidate = digits[-10:]
        if candidate[0] in "6789":
            return candidate
    return ""


def clean_words(value: str) -> list[str]:
    return [w for w in re.sub(r"\s+", " ", value).strip().split(" ") if w]


def parse_title_and_name(name: str) -> tuple[str, str]:
    words = clean_words(name)
    title = ""
    if words:
        first = words[0]
        # Support both "Dr. Rohit" and OCR/PDF forms such as "Dr.DALBIR".
        glued = re.match(r"^(DR|MR|MRS|MS|PROF)\.(?=[A-Za-z])(.+)$", first, re.I)
        if glued:
            title = glued.group(1).upper() + "."
            words[0] = glued.group(2)
        elif TITLE_RE.match(first):
            title = first.upper()
            if title in {"DR", "MR", "MRS", "MS", "PROF"}:
                title += "."
            words.pop(0)
    return title, " ".join(words)


def generate_cv_code(original_name: str, original_mobile: str) -> str:
    title, name_without_title = parse_title_and_name(original_name)
    words = clean_words(name_without_title)
    if not words:
        raise ValueError("Unable to generate CV Code because candidate name was not detected.")
    mobile = normalize_phone(original_mobile)
    if not mobile:
        raise ValueError("Unable to generate CV Code because candidate mobile number was not detected.")
    initials = "".join(
        word[0].upper() for word in words
        if re.search(r"[A-Za-z]", word)
    )
    if not initials:
        raise ValueError("Unable to generate CV Code because candidate name initials could not be determined.")
    code = f"{title + ' ' if title else ''}{initials} {mobile[-4:]}"
    if re.match(r"^CV\d", code, re.I) or "UNKNOWN" in code.upper() or code.endswith(" 0000"):
        raise ValueError("CV Code generation failed; refusing to create a placeholder code.")
    return code


def tesseract_available() -> bool:
    return shutil.which("tesseract") is not None


def page_needs_ocr(page: fitz.Page) -> bool:
    """True for scans / image-only pages and pages that only carry a tiny text
    layer (stamp, footer) on top of a raster scan."""
    words = page.get_text("words")
    if len(words) >= 40:
        return False
    if not words:
        return True
    try:
        covered = sum(r.get_area() for r in photo._embedded_image_rects(page))
    except Exception:
        covered = 0
    return covered / max(page.rect.get_area(), 1) > 0.6


def _ocr_store(page: fitz.Page) -> dict:
    doc = page.parent
    store = getattr(doc, "_cv_ocr_cache", None)
    if store is None:
        store = {}
        try:
            doc._cv_ocr_cache = store
        except Exception:
            pass
    return store


def clear_ocr_cache(doc: fitz.Document):
    try:
        doc._cv_ocr_cache = {}
    except Exception:
        pass


def get_ocr_textpage(page: fitz.Page):
    """OCR textpage for scanned pages, None for pages with a real text layer.

    Results are cached per page so a multi-step pipeline OCRs each page once.
    """
    store = _ocr_store(page)
    if page.number in store:
        return store[page.number]
    tp = None
    if page_needs_ocr(page):
        if not tesseract_available():
            raise DetectionError(
                "OCR_UNAVAILABLE",
                "This CV is a scanned/image PDF but the OCR engine (Tesseract) is not installed on the server.",
            )
        dpi = int(max(150, min(300, 2600 / (page.rect.width / 72))))
        try:
            tp = page.get_textpage_ocr(language="eng", dpi=dpi, full=True)
        except Exception as exc:
            logger.warning("OCR failed on page %s: %s", page.number + 1, exc)
            raise DetectionError("OCR_FAILED", f"OCR could not read this scanned CV: {exc}")
    store[page.number] = tp
    return tp


def _is_credential_line(text: str) -> bool:
    """"( MS Ortho, DNB Ortho, MNAMS" / "MBBS )" / "MD, DM": qualifications under a name are
    not part of the name and must never be merged into it."""
    t = text.strip()
    if t.startswith("("):
        return True
    toks = [re.sub(r"[^a-z]", "", w.lower()) for w in t.split()]
    return any(tok in DEGREE_TOKENS for tok in toks if tok)


def _is_letterspaced(words: list) -> bool:
    """Headings like "D r . M a s o o d" (expanded character spacing) arrive from the
    PDF as one word per letter."""
    return len(words) >= 8 and sum(1 for w in words if len(w[4]) == 1) >= 0.7 * len(words)


def merge_letterspaced(words: list) -> list:
    """Re-join single-letter words of one visual line into real words using the
    horizontal gaps (letter gap ~ constant, word gap clearly larger)."""
    ws = sorted(words, key=lambda w: (w[0], w[1]))
    if not _is_letterspaced(ws):
        return ws
    gaps = sorted(ws[i + 1][0] - ws[i][2] for i in range(len(ws) - 1))
    med = gaps[len(gaps) // 2]
    thr = max(1.7 * max(med, 0.5), med + 2.0)
    groups, cur = [], [ws[0]]
    for prev, w in zip(ws, ws[1:]):
        if w[0] - prev[2] > thr:
            groups.append(cur)
            cur = [w]
        else:
            cur.append(w)
    groups.append(cur)
    return [
        (min(w[0] for w in g), min(w[1] for w in g), max(w[2] for w in g), max(w[3] for w in g),
         "".join(w[4] for w in g), g[0][5], g[0][6], g[0][7])
        for g in groups
    ]


def regroup_letterspaced(words: list) -> list:
    """Find visual rows made of single-letter words (expanded character spacing,
    whatever block/line ids the PDF generator gave them) and re-join them into real
    words that all share one (block, line) id, so the row behaves like normal text."""
    if sum(1 for w in words if len(w[4]) == 1) < 8:
        return words
    order = sorted(words, key=lambda w: ((w[1] + w[3]) / 2, w[0]))
    rows: list[list] = []
    for w in order:
        cy, h = (w[1] + w[3]) / 2, max(w[3] - w[1], 1.0)
        if rows:
            last = rows[-1]
            lcy = sum((x[1] + x[3]) / 2 for x in last) / len(last)
            if abs(cy - lcy) <= 0.5 * min(h, max(last[0][3] - last[0][1], 1.0)):
                last.append(w)
                continue
        rows.append([w])
    out = []
    for row in rows:
        row.sort(key=lambda w: w[0])
        if _is_letterspaced(row):
            merged = merge_letterspaced(row)
            blk, ln = row[0][5], row[0][6]
            out.extend((m[0], m[1], m[2], m[3], m[4], blk, ln, m[7]) for m in merged)
        else:
            out.extend(row)
    return out


def page_words(page: fitz.Page, textpage=None) -> list:
    """All words of the page (text layer or OCR), letter-spaced headings merged."""
    src = textpage.extractWORDS() if textpage is not None else page.get_text("words")
    return regroup_letterspaced(src)


def line_items(page: fitz.Page, textpage=None) -> list[dict]:
    """
    Return logical PDF text lines built from PyMuPDF word coordinates.
    This is much more reliable than page.get_text('blocks') for CVs with
    labels in one column and values in another.
    """
    groups = {}
    words_source = regroup_letterspaced(textpage.extractWORDS() if textpage is not None else page.get_text("words"))
    for w in words_source:
        x0, y0, x1, y1, text, block, line, word = w
        key = (block, line)
        groups.setdefault(key, []).append(w)

    result = []
    for _, words in groups.items():
        words = sorted(words, key=lambda x: (x[0], x[1]))
        text = " ".join(w[4] for w in words).strip()
        if not text:
            continue
        rect = fitz.Rect(
            min(w[0] for w in words),
            min(w[1] for w in words),
            max(w[2] for w in words),
            max(w[3] for w in words),
        )
        result.append({"text": text, "rect": rect, "words": words})
    result.sort(key=lambda x: (x["rect"].y0, x["rect"].x0))
    return _join_label_value_cells(result)


def _join_label_value_cells(lines: list[dict]) -> list[dict]:
    """Table-style CVs ("Full Name:" | "Dr. Neha R. Chavan", "Date of Birth" | ": 06/01/1998")
    are returned by some PyMuPDF versions as separate lines. Re-join a label cell with
    the value cell on the same visual row (label ends with ":" or the value starts with ":")
    so the label/value rules behave the same on every PyMuPDF version."""
    if len(lines) < 2:
        return lines
    rows: list[list[dict]] = []
    for l in lines:
        for row in rows:
            r0 = row[0]["rect"]
            overlap = min(l["rect"].y1, r0.y1) - max(l["rect"].y0, r0.y0)
            if overlap >= 0.6 * min(l["rect"].height, r0.height):
                row.append(l)
                break
        else:
            rows.append([l])
    out: list[dict] = []
    for row in rows:
        row.sort(key=lambda l: l["rect"].x0)
        merged = [row[0]]
        for l in row[1:]:
            prev = merged[-1]
            gap = l["rect"].x0 - prev["rect"].x1
            if (prev["text"].rstrip().endswith(":") or l["text"].lstrip().startswith(":")) and 0 <= gap <= 260:
                words = sorted(prev["words"] + l["words"], key=lambda w: (w[0], w[1]))
                merged[-1] = {
                    "text": " ".join(w[4] for w in words).strip(),
                    "rect": fitz.Rect(prev["rect"]) | l["rect"],
                    "words": words,
                }
            else:
                merged.append(l)
        out.extend(merged)
    out.sort(key=lambda x: (x["rect"].y0, x["rect"].x0))
    return out


def padded_rect(page: fitz.Page, rect: fitz.Rect, px=2, py=1.5) -> fitz.Rect:
    return fitz.Rect(
        max(0, rect.x0-px),
        max(0, rect.y0-py),
        min(page.rect.width, rect.x1+px),
        min(page.rect.height, rect.y1+py),
    )


def search_rects(page: fitz.Page, text: str, textpage=None) -> list[fitz.Rect]:
    """Case-insensitive text search that works on text layers and OCR textpages.

    (page.search_for(textpage=...) insists on the very same Page object that
    created the textpage, which breaks once pages are re-fetched; searching the
    textpage directly avoids that.)"""
    if textpage is not None:
        return [fitz.Rect(q.rect) if hasattr(q, 'rect') else fitz.Rect(q) for q in textpage.search(text)]
    return [fitz.Rect(r) for r in page.search_for(text)]


def rects_for_text(page: fitz.Page, text: str, textpage=None) -> list[fitz.Rect]:
    if not text:
        return []
    return [padded_rect(page, r) for r in search_rects(page, text, textpage)]


def visual_row_matches(page: fitz.Page, pattern: re.Pattern, textpage) -> list[tuple[str, fitz.Rect]]:
    """OCR fallback: cluster words into visual rows (by vertical overlap), strip
    spaces and run the regex. Returns (matched_text, rect) pairs."""
    words = sorted(textpage.extractWORDS(), key=lambda w: ((w[1] + w[3]) / 2, w[0]))
    rows = []
    for w in words:
        cy = (w[1] + w[3]) / 2
        for row in rows:
            if abs(row["cy"] - cy) <= 0.6 * max(row["h"], w[3] - w[1]):
                row["words"].append(w)
                break
        else:
            rows.append({"cy": cy, "h": w[3] - w[1], "words": [w]})
    out = []
    for row in rows:
        ws = sorted(row["words"], key=lambda w: w[0])
        compact, spans = "", []
        for w in ws:
            spans.append((len(compact), len(compact) + len(w[4]), w))
            compact += w[4]
        for m in pattern.finditer(compact):
            sel = [w for a, b, w in spans if b > m.start() and a < m.end()]
            if sel:
                r = fitz.Rect(min(w[0] for w in sel), min(w[1] for w in sel),
                              max(w[2] for w in sel), max(w[3] for w in sel))
                out.append((m.group(0), padded_rect(page, r)))
    return out


def rects_for_visual_rows_compact(page: fitz.Page, pattern: re.Pattern, textpage) -> list[fitz.Rect]:
    return [r for _, r in visual_row_matches(page, pattern, textpage)]


def contact_location_rects(page: fitz.Page, lines: list[dict]) -> list[fitz.Rect]:
    """City/state in the header contact block without a label, e.g. a map-pin
    icon + "Jaipur", or "Siliguri, West Bengal, India | email | phone".
    Lines are split into segments at | • · – separators; a segment made *entirely*
    of place words is removed. Only the top 30% of the page is considered, so
    job locations lower in the CV are untouched."""
    out = []
    limit = page.rect.height * 0.30
    for line in lines:
        if line["rect"].y0 > limit:
            continue
        segments, cur = [], []
        for w in line["words"]:
            tok = re.sub(r"[^a-z]", "", w[4].lower())
            if not tok:                       # separator such as | • – or an icon glyph
                if cur:
                    segments.append(cur)
                cur = []
            else:
                cur.append((tok, w))
        if cur:
            segments.append(cur)
        for seg in segments:
            if 1 <= len(seg) <= 6 and all(t in PLACE_WORDS for t, _ in seg):
                for _, w in seg:
                    out.append(padded_rect(page, fitz.Rect(w[:4])))
    return out


def rects_for_regex_lines(page: fitz.Page, pattern: re.Pattern, textpage=None) -> list[fitz.Rect]:
    """
    Regex over every logical text line, then map each match back to the
    exact words covered by the match. This catches values in any page,
    not just page 1.
    """
    out = []
    for line in line_items(page, textpage):
        text = line["text"]
        for match in pattern.finditer(text):
            start, end = match.span()
            cursor = 0
            selected = []
            for w in line["words"]:
                word = w[4]
                ws = cursor
                we = cursor + len(word)
                # account for the single separator inserted between words
                if we > start and ws < end:
                    selected.append(w)
                cursor = we + 1
            if selected:
                r = fitz.Rect(
                    min(w[0] for w in selected),
                    min(w[1] for w in selected),
                    max(w[2] for w in selected),
                    max(w[3] for w in selected),
                )
                out.append(padded_rect(page, r))
    return out


BAD_NAME_RE = re.compile(
    r"\b(?:name|candidate|full|curriculum|vitae|vite|resume|cv|profile|objective|summary|experience|education|"
    r"skills?|anesthesia|anaesthesia|critical|care|professional|mobile|e-?mail|location|address|phone|contact|"
    r"page|personal|details|qualifications?|hospital|college|collage|university|institute|clinic|medical|medicine|"
    r"department|consultant|resident|specialist|physician|surgeon|surgery|senior|junior|registrar|intern|"
    r"internship|fellow|fellowship|lecturer|professor|assistant|associate|certified|licensed|registered|"
    r"references?|declaration|awards?|publications?|achievements?|training|activities|honou?rs|interests|"
    r"languages?|projects?|dob|date|birth|gender|nationality|marital|status|father|mother|husband|wife|"
    r"work|history|career|employment|summary|about|me|present|current|links?|social|linkedin|github|"
    r"\w+ologist|\w+iatrist|\w+ician|\w+ologists)\b",
    re.I,
)
NAME_STOP_FILE_WORDS = {
    "cv", "resume", "updated", "update", "final", "new", "latest", "copy", "doc", "docx", "pdf", "profile",
    "curriculum", "vitae", "scan", "scanned", "file", "version", "dr", "mr", "mrs", "ms", "prof", "my", "the",
    "of", "and", "for", "medical", "doctor", "cvs", "resumes", "image", "img", "whatsapp", "download",
    "naukri", "monster", "shine", "indeed", "linkedin", "timesjobs", "apna", "foundit",
    "col", "colonel", "maj", "major", "gen", "capt", "captain", "brig", "retd", "ret", "retired", "lt", "cdr", "surg",
}


RANK_RE = re.compile(
    r"^(?:(?:lt\.?\s*)?(?:col|colonel|maj|major|gen|general|brig|brigadier|capt|captain|cdr|cmdr|commander|surg|"
    r"sqn\s*ldr|wg\s*cdr|gp\s*capt|air\s*cmde|lt|lieutenant|subedar|hony|honorary)\b\.?\s*)+",
    re.I,
)
RETIRED_RE = re.compile(r"\(?\s*\b(?:retd|ret|retired|rtd)\b\.?\s*\)?", re.I)
BRACKET_TITLE_RE = re.compile(r"\(\s*(dr|prof|mr|mrs|ms)\s*\.?\s*\)", re.I)


def clean_name_text(text: str) -> str:
    t = re.sub(r"(?i)\bcurriculum\s+vitae\b", " ", text)                    # running header "Name  Curriculum Vitae  Page | 1"
    t = re.sub(r"(?i)\bpage\s*(?:[|:\-]\s*)?\d+(?:\s*(?:of|/)\s*\d+)?", " ", t)
    t = BRACKET_TITLE_RE.sub(lambda m: m.group(1) + ".", t)  # "(DR.)" -> "DR."
    t = RETIRED_RE.sub(" ", t)                                  # "(RETD.)" -> ""
    t = re.sub(r"[|_•·\\/\[\]{}()<>@#*~^`=+:;,\"“”]", " ", t)
    t = re.sub(r"\s+", " ", t).strip(" -–—.")
    # "DR. R. LAKSHMI SINDHUJA-CV", "Resume of Amit Sharma", "CV - Amit Sharma"
    t = re.sub(r"(?i)^(?:cv|resume|curriculum\s+vitae|biodata)\s*(?:of|[:\-–—])\s*", "", t)
    t = re.sub(r"(?i)[\s\-–—_:]*\b(?:cv|resume|curriculum\s+vitae|biodata)\b\s*$", "", t).strip(" -–—.")
    m = RANK_RE.match(t)
    if m and len(t[m.end():].split()) >= 2:                     # keep "Major Singh"
        t = t[m.end():].strip()
    return strip_trailing_degrees(t)


def strip_trailing_degrees(t: str) -> str:
    """"Dr. Sudesh Kumar MBBS MS MCh" -> "Dr. Sudesh Kumar" (credentials are not part of the name)."""
    words = t.split()
    while len(words) > 2 and re.sub(r"[^a-z]", "", words[-1].lower()) in DEGREE_TOKENS:
        words.pop()
    return " ".join(words)


def looks_like_name(text: str) -> bool:
    t = clean_name_text(text)
    if not t or len(t) > 70 or any(ch.isdigit() for ch in t):
        return False
    if BAD_NAME_RE.search(t):
        return False
    first = t.split()[0]
    if re.sub(r"[^a-z]", "", first.lower()) in DEGREE_TOKENS and not first.endswith("."):
        return False                      # "MS Orthopaedics", "MD Medicine": a degree, not "Ms." the title
    toks = [re.sub(r"[^a-z]", "", w.lower()) for w in t.split()]
    if toks and all(tok in PLACE_WORDS for tok in toks if tok):
        return False                      # "Gwalior, Madhya Pradesh"
    title, body = parse_title_and_name(t)
    words = clean_words(body)
    n = len(words)
    if not ((2 <= n <= 6) or (title and 1 <= n <= 6)):
        return False
    for w in words:
        if not re.fullmatch(r"[A-Za-z][A-Za-z.'’-]*", w):
            return False
        if not w[0].isupper():
            return False
    alpha = re.sub(r"[^A-Za-z]", "", body)
    return len(alpha) >= 5 and any(len(re.sub(r"[^A-Za-z]", "", w)) >= 3 for w in words)


SINGLE_NAME_STOP = {"cv", "resume", "curriculum", "vitae", "biodata", "profile", "summary", "contact", "about", "page"}


def looks_like_single_name(text: str) -> bool:
    """One-word names such as the large "MAYANK" at the top of a modern CV.
    Only a *candidate*: _rank_candidates additionally demands prominence."""
    t = clean_name_text(text)
    if not re.fullmatch(r"[A-Za-z][A-Za-z'’-]{2,24}", t):
        return False
    low = t.lower()
    if low in SINGLE_NAME_STOP or low in PLACE_WORDS or low in DEGREE_TOKENS or BAD_NAME_RE.search(t):
        return False
    return t[0].isupper()


def _is_name_candidate(text: str) -> bool:  # backwards compatible alias
    return looks_like_name(text)


def filename_name_hints(filename: str) -> list[str]:
    stem = re.sub(r"\.[A-Za-z0-9]{1,5}$", "", filename or "")
    toks = [t.lower() for t in re.split(r"[^A-Za-z]+", stem) if len(t) >= 3]
    return [t for t in toks if t not in NAME_STOP_FILE_WORDS]


def _email_local_hints(doc: fitz.Document) -> list[str]:
    out = []
    for page in list(doc)[:2]:
        try:
            tp = get_ocr_textpage(page)
        except DetectionError:
            tp = None
        text = " ".join(l["text"] for l in line_items(page, tp))
        for m in EMAIL_RE.finditer(text.replace(" @ ", "@")):
            out.append(m.group(0).split("@")[0].lower())
    return out


def _name_candidates(doc: fitz.Document, max_pages=2):
    """Collect header-ish lines that look like a person's name, with the
    visual prominence (font size / OCR line height) used for ranking."""
    cands = []
    for pno, page in enumerate(doc):
        if pno >= max_pages:
            break
        H = page.rect.height
        tp = get_ocr_textpage(page)
        if tp is not None:
            for line in line_items(page, tp):
                if line["rect"].y0 > H * (0.35 if pno == 0 else 0.12):
                    continue
                if line["text"].rstrip().endswith(":"):
                    continue
                text = clean_name_text(line["text"])
                if looks_like_name(text):
                    cands.append({"text": text, "page": pno, "rect": line["rect"],
                                  "size": line["rect"].height, "bold": False})
                elif looks_like_single_name(text) and line["rect"].y0 <= H * 0.22:
                    all_h = sorted(l["rect"].height for l in line_items(page, tp)) or [0]
                    others = [l["rect"].height for l in line_items(page, tp)
                              if l["rect"].y0 <= H * 0.35 and l is not line]
                    cands.append({"text": text, "page": pno, "rect": line["rect"], "size": line["rect"].height,
                                  "bold": False, "single": True, "median": all_h[len(all_h) // 2],
                                  "others_max": max(others, default=0)})
            continue
        merged_lines = line_items(page)
        raw_words = page.get_text("words")
        ls_rows = []                       # rows that were letter-spaced in the PDF ("D r . M a s o o d")
        for ml in merged_lines:
            raw_n = sum(1 for w in raw_words if ml["rect"].contains(fitz.Point((w[0] + w[2]) / 2, (w[1] + w[3]) / 2)))
            if raw_n >= 8 and raw_n >= 2 * len(ml["words"]):
                ls_rows.append(ml)
        data = page.get_text("dict")
        all_sizes = sorted(float(sp.get("size", 0)) for b in data.get("blocks", []) if b.get("type") == 0
                           for ln in b.get("lines", []) for sp in ln.get("spans", []) if sp.get("text", "").strip()) or [0]
        median_size = all_sizes[len(all_sizes) // 2]
        entries = []
        for block in data.get("blocks", []):
            if block.get("type") != 0:
                continue
            for line in block.get("lines", []):
                spans = line.get("spans", [])
                text = " ".join(sp.get("text", "") for sp in spans).strip()
                bbox = fitz.Rect(line.get("bbox", (0, 0, 0, 0)))
                if not text or bbox.y0 > H * (0.35 if pno == 0 else 0.12) or text.rstrip().endswith(":"):
                    continue                       # headings such as "Clinical Procedures:" are never names
                centre = fitz.Point((bbox.x0 + bbox.x1) / 2, (bbox.y0 + bbox.y1) / 2)
                if any(r_["rect"].contains(centre) for r_ in ls_rows):
                    continue                       # re-added below from the re-joined words
                size = max((float(sp.get("size", 0)) for sp in spans), default=0)
                bold = any("bold" in str(sp.get("font", "")).lower() or (sp.get("flags", 0) & 16) for sp in spans)
                entries.append({"text": text, "rect": bbox, "size": size, "bold": bool(bold)})
        for r_ in ls_rows:
            if r_["rect"].y0 <= H * (0.35 if pno == 0 else 0.12):
                entries.append({"text": re.sub(r"(?<=[a-z])(?=[A-Z])", " ", r_["text"]),   # "MasoodAhmed" -> "Masood Ahmed"
                                "rect": fitz.Rect(r_["rect"]), "size": r_["rect"].height / 1.1, "bold": False})
        # Text pieces on the same visual row (rank / title / name / suffix often sit in
        # separate text blocks) are merged left-to-right before judging them.
        entries.sort(key=lambda e: (round(e["rect"].y0), e["rect"].x0))
        rows = []
        for e in entries:
            for row in rows:
                last = row[-1]
                overlap = min(last["rect"].y1, e["rect"].y1) - max(last["rect"].y0, e["rect"].y0)
                gap = e["rect"].x0 - last["rect"].x1
                big = max(last["rect"].height, e["rect"].height)
                same_size = min(last["size"], e["size"]) >= 0.6 * max(last["size"], e["size"], 0.1)
                if overlap > 0.6 * min(last["rect"].height, e["rect"].height) and -2 <= gap <= 1.5 * big and same_size:
                    row.append(e)
                    break
            else:
                rows.append([e])
        infos = []
        for row in rows:
            row.sort(key=lambda e: e["rect"].x0)
            rect = fitz.Rect(row[0]["rect"])
            for e in row[1:]:
                rect |= e["rect"]
            infos.append({"rect": rect, "text": clean_name_text(" ".join(e["text"] for e in row)),
                          "size": max(e["size"] for e in row), "bold": any(e["bold"] for e in row)})
        infos.sort(key=lambda i: (i["rect"].y0, i["rect"].x0))

        # A big name that wraps ("DR. DHIRENDRA SINGH" / "SOLANKI") arrives as two stacked rows of the
        # same size and alignment: join them when the combination reads as a name.
        merged = []
        pool = list(infos)
        while pool:
            cur = pool.pop(0)
            while True:
                found = None
                for j, nxt in enumerate(pool):
                    ratio = min(cur["size"], nxt["size"]) / max(cur["size"], nxt["size"], 0.1)
                    gap = nxt["rect"].y0 - cur["rect"].y1
                    h = max(cur["rect"].height, nxt["rect"].height)
                    same_col = (abs(cur["rect"].x0 - nxt["rect"].x0) <= 8 or
                                abs((cur["rect"].x0 + cur["rect"].x1) / 2 - (nxt["rect"].x0 + nxt["rect"].x1) / 2) <= 10)
                    if ratio >= 0.85 and -2 <= gap <= 0.7 * h and same_col and not _is_credential_line(nxt["text"]):
                        combined = clean_name_text(cur["text"] + " " + nxt["text"])
                        part_ok = any(looks_like_name(t) or looks_like_single_name(t) for t in (cur["text"], nxt["text"]))
                        if part_ok and looks_like_name(combined):
                            found = (j, combined)
                            break
                if not found:
                    break
                j, combined = found
                nxt = pool.pop(j)
                cur = {"rect": fitz.Rect(cur["rect"]) | nxt["rect"], "text": combined,
                       "size": max(cur["size"], nxt["size"]), "bold": cur["bold"] or nxt["bold"]}
            merged.append(cur)

        for info in merged:
            text, rect, size = info["text"], info["rect"], info["size"]
            if looks_like_name(text):
                cands.append({"text": text, "page": pno, "rect": rect, "size": size, "bold": info["bold"]})
            elif looks_like_single_name(text) and rect.y0 <= H * 0.22:
                others = [m["size"] for m in merged if m is not info]
                cands.append({"text": text, "page": pno, "rect": rect, "size": size, "bold": info["bold"],
                              "single": True, "median": median_size, "others_max": max(others, default=0)})
    return cands


def _rank_candidates(cands, doc, filename: str):
    file_hints = filename_name_hints(filename)
    emails = _email_local_hints(doc) if cands else []
    ranked = []
    for c in cands:
        page_h = doc[c["page"]].rect.height
        if c.get("single"):
            tok = re.sub(r"[^a-z]", "", c["text"].lower())
            prominent = c["size"] >= 1.35 * max(c.get("median", 0), 1)
            unique_largest = c["size"] >= 1.25 * max(c.get("others_max", 0), 1)
            confirmed = tok in file_hints or (len(tok) >= 4 and any(tok in e for e in emails))
            if not (prominent and (confirmed or unique_largest)):
                continue
        score = c["size"] * 10 + (12 if c["bold"] else 0)
        score += max(0.0, 30.0 * (1 - c["rect"].y0 / (page_h * 0.35)))
        toks = [re.sub(r"[^a-z]", "", t.lower()) for t in c["text"].split()]
        if any(h in toks for h in file_hints):
            score += 60
        if any(len(t) >= 4 and any(t in e for e in emails) for t in toks):
            score += 25
        if parse_title_and_name(c["text"])[0]:
            score += 10
        ranked.append((score, c))
    ranked.sort(key=lambda x: -x[0])
    return [c for _, c in ranked]








def page_width_guard(rect: fitz.Rect) -> float:
    return max(180.0, rect.width * 8)


def _same_row_value(lines: list[dict], label_rect: fitz.Rect):
    candidates = []
    for line in lines:
        r = line["rect"]
        vertical_overlap = min(r.y1, label_rect.y1) - max(r.y0, label_rect.y0)
        if vertical_overlap <= 0 or r.x0 <= label_rect.x1 + 2:
            continue
        if r.x0 > label_rect.x1 + page_width_guard(label_rect):
            continue
        candidates.append(line)
    if not candidates:
        return None
    candidates.sort(key=lambda l: l["rect"].x0)
    return candidates[0]
