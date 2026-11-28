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
_ID = r"(?:[A-Z]{1,6}[\s\-/.]*){0,2}\d{3,}(?:[/\-]\d+)*[A-Z]?"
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


# =====================================================================================
# Detection helpers
# =====================================================================================
TITLE_WORDS = {"dr", "mr", "mrs", "ms", "prof"}
SEP_SPLIT_RE = re.compile(r"\s*[|•·●▪]\s*")


def _norm_tok(s: str) -> str:
    return re.sub(r"[^a-z0-9]", "", s.lower())


def _trim_sep(value: str) -> str:
    return SEP_SPLIT_RE.split(value, 1)[0].strip()


def _iter_pages(doc: fitz.Document, limit: int | None = None):
    for pno, page in enumerate(doc):
        if limit is not None and pno >= limit:
            break
        tp = get_ocr_textpage(page)
        yield pno, page, tp, line_items(page, tp)


def _value_for_label(lines: list[dict], i: int, inline: str) -> str:
    """Value of a label line: inline text, else the cell to its right, else the next line."""
    inline = (inline or "").strip()
    if inline:
        return inline
    label = lines[i]["rect"]
    right = _same_row_value(lines, label)
    if right is not None:
        return right["text"].strip()
    for nxt in lines[i + 1:i + 3]:
        gap = nxt["rect"].y0 - label.y1
        if 0 <= gap <= 1.2 * max(label.height, 8) and abs(nxt["rect"].x0 - label.x0) <= 40:
            return nxt["text"].strip()
    return ""


def _accept_labeled_name(value: str) -> str:
    v = clean_name_text(_trim_sep(value))
    if not v:
        return ""
    if looks_like_name(v) or looks_like_single_name(v):
        return v
    words = v.split()
    if (1 <= len(words) <= 6 and all(re.fullmatch(r"[A-Za-z][A-Za-z.'’-]*", w) for w in words)
            and not BAD_NAME_RE.search(v) and len(re.sub(r"[^A-Za-z]", "", v)) >= 3):
        return " ".join(w.capitalize() if w.islower() else w for w in words)
    return ""


def _name_from_label(doc: fitz.Document) -> str:
    for _, _, _, lines in _iter_pages(doc, 3):
        for i, ln in enumerate(lines):
            m = NAME_LABEL_RE.match(ln["text"])
            if not m:
                continue
            name = _accept_labeled_name(_value_for_label(lines, i, m.group(1)))
            if name:
                return name
    return ""


def _first_phone(text: str) -> str:
    for m in PHONE_RE.finditer(text):
        if _match_in_id_token(text, m):
            continue
        n = normalize_phone(m.group(0))
        if n:
            return n
    return ""


def detect_phone(doc: fitz.Document) -> str:
    labeled, other = [], []
    ocr_pages = []
    for pno, page, tp, lines in _iter_pages(doc, MAX_PAGES):
        if tp is not None:
            ocr_pages.append((page, tp))
        for i, ln in enumerate(lines):
            t = ln["text"]
            m = PHONE_LABEL_RE.match(t)
            if m:
                p = _first_phone(_value_for_label(lines, i, m.group(1)))
                if p:
                    labeled.append(p)
                    continue
            p = _first_phone(t)
            if p:
                other.append(p)
        if labeled:
            break
    if labeled or other:
        return (labeled or other)[0]
    for page, tp in ocr_pages:           # OCR often splits digits into several words
        for text, _ in visual_row_matches(page, PHONE_RE, tp):
            p = normalize_phone(text)
            if p:
                return p
    return ""


def detect_name(doc: fitz.Document, filename: str):
    """Returns (name, header_candidates_matching_name)."""
    cands = _rank_candidates(_name_candidates(doc), doc, filename)
    name = _name_from_label(doc)
    if not name and cands:
        name = cands[0]["text"]
    return name, cands


def _name_guess_from_filename(filename: str) -> str:
    return " ".join(t.capitalize() for t in filename_name_hints(filename)[:4])


def _name_variants(name: str) -> list[list[str]]:
    _, body = parse_title_and_name(clean_name_text(name))
    toks = [t for t in (_norm_tok(w) for w in clean_words(body)) if t]
    variants = []
    if toks:
        variants.append(toks)
    if len(toks) >= 3 and len(toks[0]) >= 3 and len(toks[-1]) >= 3:
        variants.append([toks[0], toks[-1]])
        variants.append([toks[-1], toks[0]])
    return variants


def _tok_eq(a: str, b: str, fuzzy: bool) -> bool:
    if a == b:
        return True
    if fuzzy and len(a) >= 4 and len(b) >= 4:
        return difflib.SequenceMatcher(None, a, b).ratio() >= 0.82
    return False


def _line_rects(page: fitz.Page, sel: list) -> list[fitz.Rect]:
    groups: dict = {}
    for w in sel:
        groups.setdefault((w[5], w[6]), []).append(w)
    out = []
    for g in groups.values():
        out.append(padded_rect(page, fitz.Rect(min(w[0] for w in g), min(w[1] for w in g),
                                               max(w[2] for w in g), max(w[3] for w in g))))
    return out


def _match_name_at(items: list, i: int, toks: list[str], fuzzy: bool):
    """End index of a match of `toks` starting at items[i], or None. Single-letter initials
    ("Miten R. Delvadiya") may sit between name parts; "Dr.Miten" (glued title) is accepted."""
    j = i
    for k, t in enumerate(toks):
        if k > 0:
            skipped = 0
            while (j < len(items) and skipped < 2 and len(items[j][1]) == 1
                   and not _tok_eq(items[j][1], t, fuzzy)):
                j += 1
                skipped += 1
        if j >= len(items):
            return None
        tok = items[j][1]
        ok = _tok_eq(tok, t, fuzzy)
        if not ok and k == 0:
            ok = any(tok == ttl + t for ttl in TITLE_WORDS)
        if not ok:
            return None
        j += 1
    return j


def _find_name_rects(page: fitz.Page, words: list, variants: list[list[str]], fuzzy: bool) -> list[fitz.Rect]:
    items = [(w, _norm_tok(w[4])) for w in words]
    items = [(w, t) for w, t in items if t]
    out: list[fitz.Rect] = []
    for toks in variants:
        i = 0
        while i < len(items):
            end = _match_name_at(items, i, toks, fuzzy)
            if end is not None:
                sel = [items[k][0] for k in range(i, end)]
                if i > 0 and items[i - 1][1] in TITLE_WORDS:
                    sel.insert(0, items[i - 1][0])
                out.extend(_line_rects(page, sel))
                i = end
            else:
                i += 1
    return out


# =====================================================================================
# Redaction
# =====================================================================================
def _span_rect(page: fitz.Page, line: dict, a: int, b: int):
    """Rectangle of the words of `line` that overlap the character span [a, b)."""
    cursor, sel = 0, []
    for w in line["words"]:
        ws, we = cursor, cursor + len(w[4])
        if we > a and ws < b:
            sel.append(w)
        cursor = we + 1
    if not sel:
        return None
    return padded_rect(page, fitz.Rect(min(w[0] for w in sel), min(w[1] for w in sel),
                                       max(w[2] for w in sel), max(w[3] for w in sel)))


def _regex_rects(page: fitz.Page, lines: list[dict], pattern: re.Pattern, accept=None) -> list[fitz.Rect]:
    out = []
    for line in lines:
        text = line["text"]
        for m in pattern.finditer(text):
            if accept is not None and not accept(m, text):
                continue
            r = _span_rect(page, line, m.start(), m.end())
            if r is not None:
                out.append(r)
    return out


def _is_label_line(text: str) -> bool:
    return bool(_ANY_LABEL_RE.match(text) or NAME_LABEL_RE.match(text) or PHONE_LABEL_RE.match(text)
                or EMAIL_LABEL_RE.match(text) or DOB_LABEL_RE.match(text))


def _is_heading(text: str) -> bool:
    t = text.strip()
    return bool(t) and t.upper() == t and len(t.split()) <= 4 and not any(c.isdigit() for c in t) and "," not in t


def _continuation(page: fitz.Page, lines: list[dict], i: int, maxn: int = 6) -> list[fitz.Rect]:
    """Wrapped lines of a multi-line address block directly under line i."""
    out, prev = [], lines[i]["rect"]
    for nxt in lines[i + 1:i + 1 + maxn + 6]:
        r = nxt["rect"]
        if r.y0 < prev.y1 - 1:                       # other column / same row
            continue
        gap = r.y0 - prev.y1
        if gap > 0.6 * max(prev.height, 8) or abs(r.x0 - lines[i]["rect"].x0) > 60:
            break
        t = nxt["text"]
        if _is_label_line(t) or _is_heading(t) or EMAIL_RE.search(t) or _first_phone(t):
            break
        out.append(padded_rect(page, r))
        prev = r
        if len(out) >= maxn:
            break
    return out


def _label_rects(page: fitz.Page, lines: list[dict], keep_label=True) -> dict[str, list[fitz.Rect]]:
    """Rectangles for label/value pairs (inline, table-cell and wrapped-block forms)."""
    out: dict[str, list[fitz.Rect]] = {"address": [], "dob": [], "family": [], "reg": []}

    def has_sep(text: str, m: re.Match) -> bool:
        return bool(re.search(r"[:\-–—]\s*$", text[:m.start(1)].rstrip() + " ")) or not m.group(1).strip()

    for i, ln in enumerate(lines):
        t = ln["text"]
        # --- address / place / location ---------------------------------------------------
        for rx, cont in ((ADDRESS_LABEL_RE, True), (PLACE_LABEL_RE, False), (LOCATION_LABEL_RE, False)):
            m = rx.match(t)
            if not m or not has_sep(t, m):
                continue
            inline = _trim_sep(m.group(1))
            if inline:
                r = _span_rect(page, ln, m.start(1), m.start(1) + len(inline))
                if r:
                    out["address"].append(r)
                if cont:
                    out["address"].extend(_continuation(page, lines, i))
            else:
                right = _same_row_value(lines, ln["rect"])
                if right is not None and not _is_label_line(right["text"]):
                    out["address"].append(padded_rect(page, right["rect"]))
                elif cont:
                    out["address"].extend(_continuation(page, lines, i))
            break
        # --- date of birth ----------------------------------------------------------------
        m = DOB_LABEL_RE.match(t)
        if m:
            inline = _trim_sep(m.group(1))
            if inline and re.search(r"\d", inline):
                r = _span_rect(page, ln, m.start(1), m.start(1) + len(inline))
                if r:
                    out["dob"].append(r)
            elif not inline:
                right = _same_row_value(lines, ln["rect"])
                if right is not None and re.search(r"\d", right["text"]):
                    out["dob"].append(padded_rect(page, right["rect"]))
        # --- family -----------------------------------------------------------------------
        m = FAMILY_LABEL_RE.match(t) or MARITAL_LABEL_RE.match(t)
        if m and t[m.end():].strip():
            r = _span_rect(page, ln, m.end(), len(t))
            if r:
                out["family"].append(r)
        elif SPOUSE_WORD_RE.match(t.strip()):
            right = _same_row_value(lines, ln["rect"])
            if right is not None:
                out["family"].append(padded_rect(page, right["rect"]))
        # --- registration -----------------------------------------------------------------
        m = REG_LABEL_RE.match(t)
        if m and m.group(1).strip() and re.search(r"\d{4,}|\d{2,}[/-]\d+", m.group(1)):
            r = _span_rect(page, ln, m.start(1), len(t))
            if r:
                out["reg"].append(r)
        elif REG_ROW_LABEL_RE.match(t):
            right = _same_row_value(lines, ln["rect"])
            if right is not None and not REG_HEADING_VALUE_RE.match(right["text"].strip()) \
                    and re.search(r"\d", right["text"]):
                out["reg"].append(padded_rect(page, right["rect"]))
        elif REG_LABEL_ONLY_RE.search(t) and i + 1 < len(lines):
            nxt = lines[i + 1]
            if REG_VALUE_ONLY_RE.match(nxt["text"]):
                out["reg"].append(padded_rect(page, nxt["rect"]))
    return out


PINCODE_RE = re.compile(r"(?i)(?:\b[A-Za-z]{3,}\s*[-–,]?\s*|\bpin(?:\s*code)?\s*[:\-–]?\s*)(?<!\d)[1-9]\d{2}\s?\d{3}(?!\d)")


def _reg_accept(m: re.Match, text: str) -> bool:
    return bool(re.search(r"\d", m.group(0)))


def _collect_page(page: fitz.Page, tp, ctx: dict, pno: int) -> dict[str, list[fitz.Rect]]:
    lines = line_items(page, tp)
    words = page_words(page, tp)
    R: dict[str, list[fitz.Rect]] = {k: [] for k in
                                      ("name", "phone", "email", "address", "dob", "family", "reg", "links", "photo", "sig")}
    fuzzy = tp is not None

    # name
    R["name"].extend(_find_name_rects(page, words, ctx["variants"], fuzzy))
    for c in ctx["header_rects"].get(pno, []):
        R["name"].append(padded_rect(page, c))

    # phone numbers (every valid number, not only the candidate's)
    def phone_ok(m, text):
        return not _match_in_id_token(text, m) and bool(normalize_phone(m.group(0)))
    R["phone"].extend(_regex_rects(page, lines, PHONE_RE, phone_ok))
    if tp is not None:
        for text, r in visual_row_matches(page, PHONE_RE, tp):
            if normalize_phone(text):
                R["phone"].append(r)

    # e-mail
    R["email"].extend(_regex_rects(page, lines, EMAIL_RE))
    if tp is not None:
        R["email"].extend(rects_for_visual_rows_compact(page, EMAIL_RE, tp))

    # labelled address / DOB / family / registration
    lab = _label_rects(page, lines)
    for k in ("address", "dob", "family", "reg"):
        R[k].extend(lab[k])
    R["dob"].extend(_regex_rects(page, lines, DOB_RE))
    R["family"].extend(_regex_rects(page, lines, RELATION_INLINE_RE))
    R["reg"].extend(_regex_rects(page, lines, REG_INLINE_RE, _reg_accept))
    for rx in REG_EXTRA_RES:
        R["reg"].extend(_regex_rects(page, lines, rx))

    # unlabeled header location (first page only) and address-like fragments in the header block
    if pno == 0:
        R["address"].extend(contact_location_rects(page, lines))
        top = [l for l in lines if l["rect"].y0 <= page.rect.height * 0.30]
        R["address"].extend(_regex_rects(page, top, ADDRESS_HEURISTIC_RE))
        R["address"].extend(_regex_rects(page, top, PINCODE_RE))

    # social links as text + link annotations
    R["links"].extend(_regex_rects(page, lines, SOCIAL_RE))
    try:
        for link in page.get_links():
            uri = (link.get("uri") or "")
            if link.get("kind") == fitz.LINK_URI and re.match(r"(?i)^(mailto:|tel:)", uri) or SOCIAL_RE.search(uri):
                R["links"].append(padded_rect(page, fitz.Rect(link["from"])))
                page.delete_link(link)
    except Exception as exc:
        logger.warning("Link scan failed on page %s: %s", pno + 1, exc)

    # signatures + photo
    try:
        ink, typed = signature.detect_signature_rects(page, lines, [fitz.Rect(w[:4]) for w in words])
        R["sig"].extend(ink)
        R["sig"].extend(padded_rect(page, r) for r in typed)
    except Exception as exc:
        logger.warning("Signature step failed on page %s: %s", pno + 1, exc)
    try:
        R["photo"].extend(photo.detect_photo_rects(page))
    except Exception as exc:
        logger.warning("Photo step failed on page %s: %s", pno + 1, exc)
    if pno == 0 and not R["photo"]:
        # Conservative fallback: a portrait-shaped embedded picture in the top part of the first page.
        try:
            area = max(page.rect.get_area(), 1)
            for er in photo._embedded_image_rects(page):
                ratio = er.width / max(er.height, 1)
                if (er.y0 <= page.rect.height * 0.35 and 0.008 <= er.get_area() / area <= 0.15
                        and 0.55 <= ratio <= 1.05):
                    R["photo"].append(er)
        except Exception as exc:
            logger.warning("Embedded photo fallback failed: %s", exc)
    return R


def _apply_redactions(page: fitz.Page, rects: list[fitz.Rect]):
    rects = [r & page.rect for r in rects]
    rects = [r for r in rects if not r.is_empty and r.width > 0.5 and r.height > 0.5]
    if not rects:
        return
    # Tightly spaced lines: a rect that bleeds into the neighbouring line would delete its glyphs too.
    rects = [fitz.Rect(r.x0, r.y0 + min(1.5, r.height * 0.18), r.x1, r.y1 - min(1.5, r.height * 0.18))
             if r.height < 40 else r for r in rects]
    for r in rects:
        page.add_redact_annot(r, fill=(1, 1, 1))
    try:
        page.apply_redactions(images=fitz.PDF_REDACT_IMAGE_PIXELS, graphics=fitz.PDF_REDACT_LINE_ART_NONE)
    except (TypeError, AttributeError):
        page.apply_redactions(images=fitz.PDF_REDACT_IMAGE_PIXELS)


def _redact_pass(doc: fitz.Document, ctx: dict) -> dict:
    counts = {"name_removed": 0, "phone_removed": 0, "email_removed": 0, "address_removed": 0,
              "dob_removed": 0, "family_removed": 0, "registration_removed": 0, "links_removed": 0,
              "photos_removed": 0, "signatures_removed": 0}
    keymap = {"name": "name_removed", "phone": "phone_removed", "email": "email_removed",
              "address": "address_removed", "dob": "dob_removed", "family": "family_removed",
              "reg": "registration_removed", "links": "links_removed", "photo": "photos_removed",
              "sig": "signatures_removed"}
    clear_ocr_cache(doc)
    collected = []
    for pno, page in enumerate(doc):
        tp = get_ocr_textpage(page)
        collected.append((page, _collect_page(page, tp, ctx, pno)))
    for page, R in collected:
        allr = []
        for k, rects in R.items():
            counts[keymap[k]] += len(rects)
            allr.extend(rects)
        _apply_redactions(page, allr)
    clear_ocr_cache(doc)
    return counts


def _strip_hidden_data(doc: fitz.Document):
    try:
        doc.set_metadata({k: "" for k in ("author", "title", "subject", "keywords", "creator", "producer",
                                          "creationDate", "modDate", "trapped", "format")})
    except Exception:
        pass
    for fn in ("del_xml_metadata",):
        try:
            getattr(doc, fn)()
        except Exception:
            pass
    try:
        doc.set_toc([])
    except Exception:
        pass
    try:
        for name in list(doc.embfile_names()):
            doc.embfile_del(name)
    except Exception:
        pass
    for page in doc:
        try:
            for w in list(page.widgets() or []):
                page.delete_widget(w)
        except Exception:
            pass
        try:
            for a in list(page.annots() or []):
                page.delete_annot(a)
        except Exception:
            pass
        try:
            for l in page.get_links():
                page.delete_link(l)
        except Exception:
            pass


def _verify(pdf_bytes: bytes, ctx: dict) -> list[str]:
    issues: list[str] = []
    d = fitz.open(stream=pdf_bytes, filetype="pdf")
    try:
        for page in d:
            tp = get_ocr_textpage(page)
            lines = line_items(page, tp)
            text = " ".join(l["text"] for l in lines)
            words = page_words(page, tp)
            if _find_name_rects(page, words, ctx["variants"][:1], tp is not None):
                issues.append("name")
            digits = re.sub(r"\D", "", text)
            rows = [t for t, _ in visual_row_matches(page, PHONE_RE, tp)] if tp is not None else []
            if any(p in digits for p in ctx["phones"]) or any(normalize_phone(t) in ctx["phones"] for t in rows):
                issues.append("mobile number")
            if EMAIL_RE.search(text.replace(" @ ", "@")):
                issues.append("email")
    finally:
        d.close()
    return sorted(set(issues))


# =====================================================================================
# Stamping
# =====================================================================================
def _stamp(doc: fitz.Document, cv_code: str, wm_text: str):
    for page in doc:
        W, H = page.rect.width, page.rect.height
        scale = max(0.6, min(2.0, min(W, H) / 595.0))
        # diagonal watermark
        fs = 26 * scale
        length = fitz.get_text_length(wm_text, fontname="helv", fontsize=fs)
        c = fitz.Point(W / 2, H / 2)
        origin = fitz.Point(c.x - length / 2, c.y + fs / 3)
        kw = dict(fontsize=fs, fontname="helv", color=(0.45, 0.45, 0.45), overlay=True,
                  morph=(c, fitz.Matrix(45)))
        try:
            page.insert_text(origin, wm_text, fill_opacity=0.55, **kw)
        except TypeError:
            page.insert_text(origin, wm_text, **kw)
        # CV code: header (always) and footer (when the bottom margin is free)
        label = f"CV Code: {cv_code}"
        small = 9 * scale
        page.insert_text((28 * scale, 14 * scale), label, fontsize=small, fontname="hebo", color=(0.1, 0.1, 0.1))
        words = page.get_text("words")
        footer_y = H - 12 * scale
        if not any(w[3] > H - 26 * scale for w in words):
            page.insert_text((28 * scale, footer_y), label, fontsize=small, fontname="hebo", color=(0.1, 0.1, 0.1))


# =====================================================================================
# Public entry point
# =====================================================================================
def process_pdf(pdf_bytes: bytes, original_filename: str = "cv.pdf", name_override: str = "",
                phone_override: str = "", watermark: str | None = None) -> ProcessResult:
    wm = resolve_watermark(watermark)
    if not pdf_bytes or not pdf_bytes[:1024].lstrip(b"\x00 \t\r\n").startswith(b"%PDF"):
        raise DetectionError("NOT_A_PDF", "This file is not a valid PDF.")
    try:
        doc = fitz.open(stream=pdf_bytes, filetype="pdf")
    except Exception:
        raise DetectionError("NOT_A_PDF", "This file is not a valid PDF.")
    try:
        if doc.needs_pass and not doc.authenticate(""):
            raise DetectionError("PASSWORD_PROTECTED", "This PDF is password protected. Please remove the password and retry.")
        if doc.page_count == 0:
            raise DetectionError("NOT_A_PDF", "This PDF has no pages.")
        if doc.page_count > MAX_PAGES:
            raise DetectionError("TOO_MANY_PAGES", f"This CV has more than {MAX_PAGES} pages.")

        # ---- detect (before any redaction) -------------------------------------------------
        name_override = (name_override or "").strip()
        phone_override = (phone_override or "").strip()
        cands: list = []
        name = clean_name_text(name_override) if name_override else ""
        if name_override and not name:
            name = name_override
        if not name:
            name, cands = detect_name(doc, original_filename)
        elif cands == []:
            cands = _rank_candidates(_name_candidates(doc), doc, original_filename)
        phone = normalize_phone(phone_override) if phone_override else detect_phone(doc)

        missing, hints = [], {}
        if not name:
            missing.append("name")
            guess = _name_guess_from_filename(original_filename)
            if guess:
                hints["name_guess"] = guess
        if not phone:
            missing.append("mobile")
            if phone_override:
                hints["phone_guess"] = phone_override
        if missing:
            raise DetectionError(
                "DETAILS_NOT_DETECTED",
                "We could not read the candidate's " + " and ".join(
                    "mobile number" if m == "mobile" else m for m in missing) + " automatically. Please type it below.",
                missing=missing, hints=hints)

        cv_code = generate_cv_code(name, phone)

        # ---- redact -------------------------------------------------------------------------
        variants = _name_variants(name)
        header_rects: dict[int, list[fitz.Rect]] = {}
        for c in cands:
            ctoks = [_norm_tok(w) for w in clean_words(c["text"])]
            if variants and all(any(_tok_eq(t, v, False) for t in ctoks) for v in variants[0]):
                header_rects.setdefault(c["page"], []).append(fitz.Rect(c["rect"]))
        ctx = {"variants": variants, "header_rects": header_rects, "phones": {phone}}
        scanned = [i + 1 for i, p in enumerate(doc) if page_needs_ocr(p)]

        counts: dict = {}
        issues: list[str] = []
        for attempt in range(2):
            c_ = _redact_pass(doc, ctx)
            for k, v in c_.items():
                counts[k] = counts.get(k, 0) + v
            issues = _verify(doc.tobytes(), ctx)
            if not issues:
                break
            logger.info("Post-check found %s; running another pass", issues)

        # ---- finish -------------------------------------------------------------------------
        _strip_hidden_data(doc)
        _stamp(doc, cv_code, wm["text"])
        out = doc.tobytes(garbage=4, deflate=True, encryption=fitz.PDF_ENCRYPT_NONE)
        filename = f"{re.sub(r'[^A-Za-z0-9]+', '_', cv_code).strip('_')}_{wm['suffix']}.pdf"
        report = {**counts, "pages": doc.page_count, "scanned_pages": scanned,
                  "verified": not issues, "issues": issues, "watermark": wm["key"]}
        logger.info("Processed %s: code=%s pages=%s verified=%s", original_filename, cv_code, doc.page_count, not issues)
        return ProcessResult(pdf_bytes=out, cv_code=cv_code, filename=filename,
                             logs={"source_file": original_filename}, report=report)
    finally:
        try:
            doc.close()
        except Exception:
            pass
