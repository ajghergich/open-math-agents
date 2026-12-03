"""Build the research note with Python 3 and ReportLab, using the adjacent evidence/."""
import csv
import json
import os
from pathlib import Path
from xml.sax.saxutils import escape

from reportlab.lib import colors
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

from circuit_figures import draw_circuit

here = Path(__file__).resolve().parent
evidence = here.parent / "evidence"
witnesses = json.loads((evidence / "lower-witnesses.json").read_text())
with (evidence / "survivors.tsv").open() as table:
    survivors = list(csv.DictReader(table, delimiter="\t"))

proof_commit = "cbbb07dab649c3b11cfb5c5428f0255b3d5cf3dc"
repo = "https://github.com/ajghergich/open-math-agents"
proof_url = f"{repo}/tree/{proof_commit}"
paper = here / "A340708-resistor-denominators.pdf"
os.environ["SOURCE_DATE_EPOCH"] = "1796256000"
c = Canvas(str(paper), pagesize=letter, invariant=1, pageCompression=1)
c.setTitle("Maximum resistance denominators for 19 and 20 unit resistors")
c.setAuthor("AJ Ghergich / Math is Hard")
c.setSubject("A proof of two finite conjectures in OEIS A340708")
c.setCreator("Math is Hard research notes")

reg, bold, italic = "Times-Roman", "Times-Bold", "Times-Italic"
font_dir = Path("/System/Library/Fonts/Supplemental")
if (font_dir / "Georgia.ttf").exists():
    for name, filename in [("Note", "Georgia.ttf"), ("NoteB", "Georgia Bold.ttf"),
                           ("NoteI", "Georgia Italic.ttf")]:
        pdfmetrics.registerFont(TTFont(name, str(font_dir / filename)))
    reg, bold, italic = "Note", "NoteB", "NoteI"
    pdfmetrics.registerFontFamily(reg, normal=reg, bold=bold, italic=italic, boldItalic=italic)

ink = colors.HexColor("#142F36")
accent = colors.HexColor("#116351")
muted = colors.HexColor("#445F66")
rule = colors.HexColor("#B4C9C3")
wash = colors.HexColor("#EDF5F1")
L, R = 58, 554
W = R - L


def line(x, y, x2, y2, color=rule, width=0.7):
    c.setStrokeColor(color)
    c.setLineWidth(width)
    c.line(x, y, x2, y2)


def txt(x, y, text, font=reg, size=10, color=ink):
    c.setFillColor(color)
    c.setFont(font, size)
    c.drawString(x, y, text)


def para(top, text, *, x=L, width=W, size=10.4, leading=15, color=ink):
    style = ParagraphStyle("body", fontName=reg, fontSize=size, leading=leading,
                           textColor=color, splitLongWords=False)
    paragraph = Paragraph(text, style)
    _, height = paragraph.wrap(width, 720)
    paragraph.drawOn(c, x, top - height)
    return top - height


def heading(y, label, size=15.5):
    txt(L, y, label, bold, size)
    return y - 12


def page(n, label):
    txt(L, 752, "MATH IS HARD", "Helvetica-Bold", 9, accent)
    txt(143, 752, "/   OEIS A340708", "Helvetica", 9, muted)
    c.setFont("Helvetica", 8.5)
    c.drawRightString(R, 752, label)
    line(L, 741, R, 741)
    line(L, 49, R, 49)
    txt(L, 34, "A. Ghergich  ·  December 3, 2026  ·  Revised edition", "Helvetica", 8, muted)
    c.drawRightString(R, 34, str(n))


def end(y):
    if y < 57:
        raise ValueError(f"Content below footer on page {c.getPageNumber()}: {y}")
    c.showPage()


page(1, "The result")
txt(L, 698, "Maximum resistance denominators", bold, 24)
txt(L, 666, "for 19 and 20 unit resistors", bold, 24)
txt(L, 632, "AJ Ghergich  ·  Math is Hard", reg, 12)
txt(L, 612, "AI-assisted research note  /  Revised December 3, 2026", "Helvetica", 9, muted)
y = para(580, "<b>Abstract.</b> Write the effective resistance of a circuit of unit resistors as a fraction in lowest terms. We prove the two values that Hugo Pfoertner conjectured in 2021 for OEIS A340708 [1]. Previously posted circuits attain both values [3]. To show that no circuit can do better, we bound the denominator by the number of spanning trees. Only ten graphs then need individual terminal checks. A separate proof in Lean verifies both maxima.")
c.setFillColor(wash)
c.roundRect(L, y - 134, W, 120, 6, stroke=0, fill=1)
txt(L + 14, y - 36, "Theorem", bold, 13, accent)
para(y - 46, "Let <i>D(n)</i> consist of the reduced denominators of the effective resistances of circuits with exactly <i>n</i> one-ohm resistors. The terminals are distinct. Each resistor lies on a path between them that visits no junction twice. Parallel resistors are allowed. Then",
     x=L + 14, width=W - 28, size=10.4, leading=14.5)
txt(L + 14, y - 118, "max D(19) = 22,233     and     max D(20) = 39,918.", bold, 15, accent)
y = para(y - 153, "Here “path” follows the simple-path convention for the networks in A337517 [2]. A340708 also asks at what resistor count the largest numerator and largest denominator first differ. This proof leaves that question open.")
y = heading(y - 33, "Prior work and credit")
y = para(y, "Rainer Rosenthal created A340708. Pfoertner proposed these two values on April 19, 2021 [1]. In May 2023, Zhao Hui Du supplied the counts of distinct resistances for 19 and 20 resistors [2]. Those published counts alone do not identify the largest denominators. We prove that every admissible circuit obeys the stated bounds. Priority for computing the values is unknown.")
y = para(y - 9, "The contributor <i>retiredrats</i> posted the formal statement [4]. On December 1, 2026, <i>Air-crypto</i> posted explicit circuits and Lean checks for both lower bounds [3]. Fedor Karpelevitch’s 2025 program studied a related objective, the closest resistance to one from either side [5].")
y = para(y - 9, "AJ Ghergich directed the work. Codex with GPT-6.2 Astra developed and checked the exhaustive upper bounds. Fable 5.2 in Claude Desktop formalized the upper bounds and combined them with the earlier witnesses.")
end(y)

page(2, "Attaining circuits")
y = heading(710, "Two circuits that attain the bounds", 19)
y = para(y - 2, "Each line is a one-ohm resistor. Only numbered circles are junctions. The filled circles mark the terminals. A break where two lines cross keeps the wires separate. Each pair below the drawing names the endpoints of one resistor.", size=10, leading=14)
for witness, figure, baseline in zip(witnesses, ("1a", "1b"), (631, 337)):
    n = witness["resistors"]
    numerator = witness["volts"][1] - witness["volts"][0]
    denominator = witness["denominator"]
    txt(L, baseline, f"Figure {figure}.  {n} resistors", bold, 11.7)
    fraction = f"Resistance between 1 and 0  =  {numerator:,} / {denominator:,} ohm"
    c.setFont(italic, 11.1)
    c.setFillColor(accent)
    c.drawRightString(R, baseline, fraction)
    draw_circuit(c, n, witness["edges"], L + 13, baseline - 224, 470, 218)
    edges = sorted(tuple(sorted(edge)) for edge in witness["edges"])
    listing = ", ".join(f"{a}–{b}" for a, b in edges)
    y = para(baseline - 231, f"<b>Edges.</b> {listing}.", size=9.6, leading=13)
    if n == 19:
        line(L, baseline - 272, R, baseline - 272)
end(y)

page(3, "Proof by graph enumeration")
y = heading(706, "Why a denominator divides a tree count", 18)
y = para(y, "Treat each resistor as an edge and each used junction as a vertex. The path condition makes this graph connected and excludes loops. A spanning tree joins all its vertices without forming a cycle. Let <i>t(G)</i> be the number of such trees, counting parallel edges as distinct choices.")
y = para(y - 10, "Ground terminal <i>b</i> and send one unit of current into terminal <i>a</i> and out of <i>b</i>. The network Laplacian has vertex degrees on its diagonal. Its other entries are minus the number of edges between each pair. Deleting the ground row and column gives a matrix <i>M</i>. Kirchhoff’s current law says that <i>M</i> times the remaining voltage vector is the unit vector at <i>a</i>.")
y = para(y - 10, "The matrix-tree theorem gives det(<i>M</i>) = <i>t(G)</i> &gt; 0. Cramer’s rule writes the voltage at <i>a</i> as an integer cofactor divided by <i>t(G)</i>. With unit current, this voltage equals the resistance. Its reduced denominator therefore divides <i>t(G)</i>.")
y = heading(y - 35, "Reducing the search")
y = para(y, "Let <i>S(m)</i> be the largest tree count of a simple graph with <i>m</i> edges and minimum degree at least three. Set it to zero for an empty class. With <i>U(0) = U(1) = 1</i>, define")
txt(L + 50, y - 24, "U(m) = max { S(m), U(m − 1) + U(m − 2) }   for m ≥ 2.", italic, 13, accent)
y = para(y - 39, "We show by induction that <i>U(m)</i> bounds the tree count of every connected loopless multigraph with <i>m</i> edges. A graph with zero or one edge has one tree if connected. The recurrence makes <i>U</i> nondecreasing, so each bound also covers fewer edges.")
y = para(y - 9, "<b>Parallel edges.</b> Split the trees according to whether they use one chosen edge. Deleting it leaves <i>m − 1</i> edges. Contracting it turns its parallel mate into a loop. Discarding loops leaves at most <i>m − 2</i> edges.")
y = para(y - 9, "<b>Low degree.</b> A leaf edge is forced. Removing the leaf preserves the tree count. In a simple graph at a vertex of degree two, contract or delete one incident edge. Contraction leaves <i>m − 1</i> edges. Deletion disconnects the graph or leaves a forced leaf edge whose removal leaves <i>m − 2</i> edges. Every remaining graph belongs to the class for <i>S(m)</i>.")
y = para(y - 11, "For <i>v</i> vertices in the remaining class, 3<i>v</i> ≤ 2<i>m</i> and <i>m</i> ≤ <i>v(v − 1)/2</i>. We enumerated one graph per relabelling class with <font name='Courier'>geng</font> from nauty 2.9.3 [7]. Across all 51 feasible sizes through 20 edges, the census contained 744,328 graphs. A separate count of labelled graphs checked coverage at each size.")
y = para(y - 11, "Relabelling vertices preserves the tree count. After comparing that count with the target denominator, we can discard every graph below the target. For each remaining graph, we consider all choices of terminals, even if a choice fails the simple-path condition. This gives an upper bound for every admissible choice.")
end(y)

page(4, "Upper bounds and formal verification")
y = heading(706, "Ten graphs reach the tree-count thresholds", 18)
y = para(y, "The census gives <i>U(17) = 7,168</i>, <i>U(18) = 12,584</i> and <i>U(19) = 22,720</i>. These match the tree maxima reported by Marín Muñoz [6]. Adding successive bounds gives 19,752 for 19 edges and 35,304 for 20 edges in the parallel-edge and low-degree cases. Both fall below the required denominator.")
y = para(y - 9, "Of 132,184 simple graphs in the 19-edge census, six reached 22,233 trees. Of 568,636 in the 20-edge census, four reached 39,918. For each graph, the table gives the largest reduced denominator across every unordered pair of distinct terminals.")
top = y - 22
for m, x in [(19, L), (20, 317)]:
    txt(x, top, f"{m} resistors", bold, 12, accent)
    line(x, top - 8, x + 232, top - 8)
    txt(x, top - 24, "Spanning trees", "Helvetica-Bold", 9, muted)
    txt(x + 111, top - 24, "Largest denominator", "Helvetica-Bold", 9, muted)
    group = sorted((r for r in survivors if int(r["m"]) == m), key=lambda r: int(r["trees"]))
    for index, row in enumerate(group):
        hit = int(row["max_denominator"]) in (22233, 39918)
        for dx, key in [(0, "trees"), (111, "max_denominator")]:
            txt(x + dx, top - 42 - 18 * index, f"{int(row[key]):,}",
                bold if hit else reg, 10.8, accent if hit else ink)
y = para(top - 149, "All 270 terminal pairs at 19 edges and all 200 at 20 edges were checked by exact voltage equations. A large tree count need not yield a large denominator. The graphs with 40,500 and 40,960 trees both give a largest denominator of just 20. Figure 1 shows that the two bounds are attained even with the simple-path requirement.")
y = heading(y - 34, "What the Lean proof checks")
y = para(y, "Lean [8] proves coverage independently of the census. It groups graphs by their lists of vertex degrees and checks 11,264 bounds derived by deleting or contracting edges. Its corresponding bounds at 17, 18 and 19 edges are 7,346, 13,173 and 22,720. The sums 20,519 and 35,893 still exclude every parallel-edge and low-degree case.")
y = para(y - 9, "For 36 degree lists Lean also checks a finite search with 36,153 completed graphs. It discards a branch only with a checked justification, such as a change of labels that takes every completion to an earlier graph in a fixed ordering. Just three lists can reach a target. At 19 edges there are two vertices of degree 3 and eight of degree 4. At 20 edges there are ten of degree 4, or four of degree 3 and seven of degree 4.")
y = para(y - 9, "On the ten surviving graphs, integer voltage assignments certify the resistance for each terminal pair. Combining the upper bounds with the witnesses gives both greatest-element statements. Page 5 gives the exact theorem name and the command to check it.")
end(y)

page(5, "Proof package and references")
y = heading(707, "Check the proof from its archived sources", 18)
y = para(y, f"Install Git, Python 3 and Elan (the Lean toolchain manager). With <font name='Courier'>lake</font> on your path and network access for the first run, check out the <link href='{proof_url}' color='#116351'><u>archived proof package</u></link> and run its verifier from the repository root.")
commands = [
    "git clone --branch evidence-oeis-a340708 --depth 1 " + chr(92),
    "    " + repo + ".git",
    "cd open-math-agents",
    "git rev-parse HEAD",
    "sh verify.sh --fetch-cache",
]
for command in commands:
    y -= 14
    txt(L, y, command, "Courier", 8.55, ink)
y = para(y - 10, f"The command <font name='Courier'>git rev-parse HEAD</font> should print <font name='Courier'>{proof_commit}</font>. Later runs can use <font name='Courier'>sh verify.sh</font>. Each run compiles all 53 proof and control modules with Lean 4.27.0 and the pinned Mathlib revision [8]. The table and case checks alone took about 45 minutes on the original Mac. The table check used about 6.4 GB of memory.", size=9.8, leading=13.6)
y = para(y - 7, "The verifier checks the theorem against the catalog definitions, then prints these final lines.", size=9.8, leading=13.6)
for output in ["'OMA.S_oeis_a340708.main' depends on axioms: [propext, Classical.choice, Quot.sound]",
               "Verified both exact maxima against the catalog definitions."]:
    y -= 13
    txt(L, y, output, "Courier", 8.3, accent)
y = para(y - 10, "The archive includes the original build log, the ten graph encodings, all 470 terminal fractions and both witness circuits. The archive omits the separate census generator and coverage checker for the 744,328 graphs on pages 3–4. Reproducing that census needs those additional tools. The formal proof verifies the maxima directly from the Lean sources in the archive.", size=10.2, leading=14.7)
y = para(y - 9, "The file <font name='Courier'>proof.sha256</font> lists the SHA-256 digest of every Lean proof file. Its own SHA-256 digest is", size=10.2, leading=14.7)
y -= 14
txt(L, y, "0f17dae9ea1869818e72211fedf7ee7e43eacffe1ae16953b637f67700c2975d", "Courier", 8.8)
y = heading(y - 30, "References and software")
refs = [
    ("1", "R. Rosenthal. OEIS A340708, revision 30 (consulted Dec. 3, 2026). Conjecture by H. Pfoertner (2021).", "https://oeis.org/A340708"),
    ("2", "R. Rosenthal and H. Pfoertner. OEIS A337517, revision 77 (consulted Dec. 3, 2026). See also the network definition attributed to J. Karnofsky in A180414.", "https://oeis.org/A337517"),
    ("3", "Air-crypto. Explicit attaining circuits and Lean checks. Left to Solve, PR 175551.", "https://github.com/lefttosolve2/open-math-agents/pull/175551"),
    ("4", "retiredrats. Formal statement for A340708. Left to Solve, PR 121225.", "https://github.com/lefttosolve2/open-math-agents/pull/121225"),
    ("5", "F. Karpelevitch. saigon, a search for resistances approaching one. See A339548 and A339808.", "https://github.com/fedork/saigon"),
    ("6", "C. Marín Muñoz. Maximum number of spanning trees of a multigraph with m edges: exact values for m ≤ 22. Zenodo (2026).", "https://doi.org/10.5281/zenodo.24561280"),
    ("7", "B. D. McKay and A. Piperno. Practical Graph Isomorphism, II. J. Symbolic Comput. 60 (2014), 94–112.", "https://doi.org/10.1016/j.jsc.2013.09.003"),
    ("8", "Lean 4 and Mathlib. Software and mathematical library.", "https://lean-lang.org/"),
]
for number, label, url in refs:
    urls = f"<link href='{url}' color='#116351'>{escape(url.removeprefix('https://'))}</link>"
    if number == "2":
        urls += "  ·  <link href='https://oeis.org/A180414' color='#116351'>oeis.org/A180414</link>"
    if number == "8":
        urls += "  ·  <link href='https://github.com/leanprover-community/mathlib4' color='#116351'>github.com/leanprover-community/mathlib4</link>"
    y = para(y, f"<b>[{number}]</b> {escape(label)}  {urls}", size=9.4, leading=13) - 4.5
end(y)
c.save()
