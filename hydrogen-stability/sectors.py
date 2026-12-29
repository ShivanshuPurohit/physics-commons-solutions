"""Draw the manuscript's vector table from a completed check.cpp run."""
from decimal import Decimal, ROUND_CEILING
from pathlib import Path
import re
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

log = Path("evidence/clang.log").read_text()
assert log.endswith("VERIFIED finite-sector inequalities\n")
rows = re.findall(r"^\( *(\d+), *(\d+)\) \w+\s+([\d.]+)$", log, re.M)
expected = {(2, 1)} | {(n, p) for n in range(2, 13) for p in range(2, 15-n)}
assert {(int(n), int(p)) for n, p, _ in rows} == expected
pdf = Canvas("sectors.pdf", pagesize=(541, 289), invariant=1)
pdf.setTitle("Binding-cost bounds by electron and proton count")
navy, teal = "#173957", "#12645F"


def label(x, y, text, size=9, bold=False, color=navy, center=True):
    pdf.setFont("Helvetica-Bold" if bold else "Helvetica", size)
    pdf.setFillColor(HexColor(color))
    (pdf.drawCentredString if center else pdf.drawString)(x, y, text)


label(282, 277, "Protons", 10, True)
pdf.saveState()
pdf.translate(8, 130)
pdf.rotate(90)
label(0, 0, "Electrons", 10, True)
pdf.restoreState()
for p in range(1, 13):
    label(50 + 42*p - 42, 260, str(p), 9, True)
for n in range(2, 13):
    label(20, 239 - (n-2)*23, str(n), 9, True)

for n, p, value in rows:
    # The diagnostic print has ten digits after the decimal point.
    v = (Decimal(value) + Decimal("0.0000000001")).quantize(Decimal("0.0001"), rounding=ROUND_CEILING)
    x, y = 50 + 42*(int(p)-1), 239 - (int(n)-2)*23
    color = navy if v >= Decimal(".4935") else teal if v >= Decimal(".49") else (
        "#BCE1DA" if v >= Decimal(".475") else "#E5F1F1" if v >= Decimal(".45") else "#EEF2F7")
    pdf.setFillColor(HexColor(color))
    pdf.rect(x-20.2, y-7.6, 40.4, 21.4, stroke=0, fill=1)
    label(x, y, str(v), 9.2, color in (navy, teal), "#FFFFFF" if color in (navy, teal) else navy)

label(306, 75, "Closest to the limit", 10.5, True, center=False)
label(306, 55, "The largest bound occurs at", 10, center=False)
label(306, 41, "six electrons and seven protons.", 10, center=False)
label(306, 19, "All 67 bounds are below 0.494.", 10, True, teal, False)
pdf.showPage()
pdf.save()
