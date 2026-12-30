"""Add editorial page furniture and an outline to the typeset math layer."""
from io import BytesIO
from pathlib import Path
from argparse import ArgumentParser
from pypdf import PdfReader, PdfWriter
import reportlab
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib import colors

SECTIONS = [
    "Main result", "Coordinates", "Structure", "Sixteen triples",
    "Product construction", "The four-word sieve", "Divisibility",
    "Equal weights", "Uniform construction", "Two centers", "Reduction", "Residual equation", "Length bound",
    "Prefix replacement", "Six rows", "Counting", "Directions", "Trailing ones", "Weight profiles",
    "Unique profiles", "The sharp cutoff", "Degree bounds", "Multiplicity", "Length tests",
    "Fixed profiles", "Interior insertion", "Coverage", "Density one", "Many parameters",
    "Renewal calculation", "Projected triples", "Row restrictions", "Gap bound",
    "Two gaps", "The pure suffix", "The next zero", "Integral completions",
    "The second pair", "Reverse search",
    "Exact local counts", "Local sieve", "One-bit descent", "Final residues", "Height eight",
    "Six-word lists", "Short pieces", "Constructive count", "Exactness",
    "Exponential growth", "Stabilization", "Leading term", "Length distribution",
    "The limiting law", "Two short words", "The shortest caps",
    "Two zeros per word", "An integer pivot", "Arbitrary width",
    "One zero per word", "Counting by offset", "Evidence and references"
]
FONT_PATH = Path(reportlab.__file__).resolve().parent/"fonts"
pdfmetrics.registerFont(TTFont("Vera",str(FONT_PATH/"Vera.ttf")))
pdfmetrics.registerFont(TTFont("VeraBold",str(FONT_PATH/"VeraBd.ttf")))
INK = colors.HexColor("#0C5356")
SLATE = colors.HexColor("#536875")
LIGHT = colors.HexColor("#D1DEDE")
GOLD = colors.HexColor("#B65E27")


def frame(i,w,h,running="BINARY EXCEDANCE WORDS"):
    b=BytesIO()
    c=canvas.Canvas(b,pagesize=(w,h),invariant=1,initialFontName="Vera")
    c.setTitle(SECTIONS[i])
    c.setAuthor("")
    a=w*26/210
    c.setStrokeColor(LIGHT)
    c.setLineWidth(.6)
    c.line(a,h-51,w-a,h-51)
    c.line(a,49,w-a,49)
    c.setFillColor(INK)
    c.setFont("VeraBold",8.5)
    c.drawString(a,h-40,running)
    c.setFillColor(SLATE)
    c.setFont("Vera",8.5)
    c.drawRightString(w-a,h-40,SECTIONS[i].upper())
    c.setFillColor(GOLD)
    c.rect(a,h-52,34,2,stroke=0,fill=1)
    c.setFillColor(SLATE)
    c.setFont("Vera",8)
    label = "ANONYMOUS REVIEW DRAFT"
    number = "{:02d}   /   {:02d}".format(i+1,len(SECTIONS))
    c.drawString(a,32,label)
    c.drawRightString(w-a,32,number)
    start = a + pdfmetrics.stringWidth(label, "Vera", 8) + 22
    end = w - a - pdfmetrics.stringWidth(number, "Vera", 8) - 22
    step = (end-start)/len(SECTIONS)
    for k in range(len(SECTIONS)):
        c.setFillColor(INK if k==i else LIGHT)
        c.rect(start+step*k,33,step*.68,2.2,stroke=0,fill=1)
    c.showPage()
    c.save()
    b.seek(0)
    return PdfReader(b).pages[0]



# Some xdvipdfmx versions omit text maps for certain Computer Modern
# Type 1 math fonts. Their original TeX character positions are preserved.
# This changes extraction only, never the glyphs or the mathematics.
def math_text_maps(reader,writer, *, small_symbols=False):
    from pypdf.generic import NameObject, DecodedStreamObject
    glyphs={
        "CMSY10":{0:"−",1:"·",2:"×",6:"±",10:"⊗",17:"≡",18:"⊆",20:"≤",21:"≥",24:"∼",33:"→",49:"∞",
                  50:"∈",54:"\u0338",55:"↦",66:"ℬ",85:"𝒰",91:"∪",98:"⌊",99:"⌋",102:"{",103:"}",106:"|"},
        "CMEX10":{0:"(",1:")",8:"{",9:"}",12:"⏐",18:"(",19:")",48:"⎛",49:"⎞",64:"⎝",65:"⎠",
                  66:"⎜",67:"⎟",81:"∏",88:"∑",89:"∏"},
    }
    if small_symbols:
        # The 8pt and 10pt symbol fonts share TeX slots. Keep the default
        # mapping stable for the older review copies.
        glyphs["CMSY10"].update({48:"′",62:"⊤",94:"∧",107:"‖",112:"√"})
        glyphs["CMSY8"]=glyphs["CMSY10"]
        glyphs["CMEX10"][112]="√"
    for page in reader.pages:
        for item in page["/Resources"]["/Font"].values():
            font=item.get_object()
            family=str(font["/BaseFont"]).split("+")[-1]
            if family not in glyphs or "/ToUnicode" in font:
                continue
            pairs=[f"<{k:02X}> <{v.encode('utf-16-be').hex().upper()}>" for k,v in glyphs[family].items()]
            text="\n".join(["/CIDInit /ProcSet findresource begin","12 dict begin","begincmap",
                            "/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def",
                            "/CMapName /"+family+"-UCS def","/CMapType 2 def",
                            "1 begincodespacerange","<00> <FF>","endcodespacerange",
                            f"{len(pairs)} beginbfchar",*pairs,"endbfchar","endcmap",
                            "CMapName currentdict /CMap defineresource pop","end","end",""])
            stream=DecodedStreamObject()
            stream.set_data(text.encode("ascii"))
            font[NameObject("/ToUnicode")]=writer._add_object(stream)


def compose(source,target):
    raw=PdfReader(source)
    if len(raw.pages)!=len(SECTIONS):
        raise ValueError(f"Unexpected page count: {len(raw.pages)}")
    out=PdfWriter()
    out.add_metadata({"/Title":"Unimodular bases of binary excedance words",
                      "/Author":"","/Subject":"Anonymous review draft"})
    for i,page in enumerate(raw.pages):
        w,h=map(float,(page.mediabox.width,page.mediabox.height))
        page.merge_page(frame(i,w,h))
        out.add_page(page)
        out.add_outline_item(SECTIONS[i],i)
    math_text_maps(out,out)
    out.write(target)
    result=PdfReader(target)
    print(len(result.pages),"pages,",len(result.outline),"bookmarks,",
          sum(len(p.get("/Annots",[])) for p in result.pages),"links")


if __name__=="__main__":
    cli=ArgumentParser()
    cli.add_argument("source",type=Path)
    cli.add_argument("output",type=Path)
    a=cli.parse_args()
    compose(a.source,a.output)
