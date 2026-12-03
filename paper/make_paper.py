"""Render the research note. Run with Python, ReportLab and the adjacent evidence folder."""
import csv
import json
from pathlib import Path
from xml.sax.saxutils import escape
import os

from reportlab.lib import colors
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

here = Path(__file__).resolve().parent
case = here.parent
witnesses = json.loads((case / "evidence/lower-witnesses.json").read_text())
with (case / "evidence/survivors.tsv").open() as f:
    survivors = list(csv.DictReader(f, delimiter="\t"))
layout = [
    [(25.28,67.32),(119.32,60.36),(56.81,145.6),(77.52,106.92),(77,71.65),(190.76,67.42),(146,88.65),(120.17,117.42),(108.07,19),(159.08,145.66)],
    [(56.81,145.6),(190.76,67.42),(88,63.49),(128,114.51),(25.28,67.32),(145.98,88.08),(125.98,62.57),(90.02,115.43),(159.08,145.66),(70.02,89.92),(108.07,19)],
]

paper = here / "A340708-resistor-denominators.pdf"
os.environ["SOURCE_DATE_EPOCH"] = "1796256000"  # 2026-12-03 UTC
c = Canvas(str(paper), pagesize=letter, invariant=1, pageCompression=1)
c.setTitle("Maximum resistance denominators for networks of 19 and 20 unit resistors")
c.setAuthor("AJ Ghergich / Math is Hard")
c.setCreator("Math is Hard research notes")
c.setSubject("A proof of the two finite conjectures in OEIS A340708")
reg, bold, italic = "Times-Roman", "Times-Bold", "Times-Italic"
font_dir = Path("/System/Library/Fonts/Supplemental")
if (font_dir / "Georgia.ttf").exists():
    for name, file in [("Note","Georgia.ttf"),("NoteB","Georgia Bold.ttf"),("NoteI","Georgia Italic.ttf")]:
        pdfmetrics.registerFont(TTFont(name, str(font_dir/file)))
    reg,bold,italic = "Note","NoteB","NoteI"
    pdfmetrics.registerFontFamily("Note", normal=reg, bold=bold, italic=italic, boldItalic=italic)
ink=colors.HexColor("#152d35"); accent=colors.HexColor("#006655")
muted=colors.HexColor("#456069"); pale=colors.HexColor("#d2e0de")
L=58; R=554; W=R-L

def line(x,y,x2,y2,color=pale,width=.7):
    c.setStrokeColor(color);c.setLineWidth(width);c.line(x,y,x2,y2)
def txt(x,y,s,font=reg,size=10,col=ink):
    c.setFillColor(col);c.setFont(font,size);c.drawString(x,y,s)
def center(x,y,s,font=reg,size=10,col=ink):
    c.setFillColor(col);c.setFont(font,size);c.drawCentredString(x,y,s)
def para(y,s,w=W,x=L,size=10.4,leading=15,font=reg,col=ink):
    sty=ParagraphStyle("p",fontName=font,fontSize=size,leading=leading,textColor=col,spaceAfter=0,allowWidows=1,allowOrphans=1)
    obj=Paragraph(s,sty); _,height=obj.wrap(w,710);obj.drawOn(c,x,y-height);return y-height
def head(y,title):txt(L,y,title,bold,16);return y-13
def page(n,title):
    txt(L,752,"MATH IS HARD", "Helvetica-Bold",9,accent);txt(143,752,"/   OEIS A340708", "Helvetica",9,muted)
    c.setFont("Helvetica",8.5);c.setFillColor(muted);c.drawRightString(R,752,title)
    line(L,741,R,741);line(L,49,R,49);txt(L,34,"A. Ghergich  ·  December 3, 2026","Helvetica",8,muted)
    c.drawRightString(R,34,str(n))
def formula(y,s):
    center(306,y,s,italic,15,accent);return y-22
def end(y):
    if y < 56:raise ValueError(f"Content below footer: {y}")
    c.showPage()
def cross(a,b,h,k):
    r=(b[0]-a[0],b[1]-a[1]);s=(k[0]-h[0],k[1]-h[1]);q=(h[0]-a[0],h[1]-a[1]);det=r[0]*s[1]-r[1]*s[0]
    if abs(det)<1e-8:return None
    t=(q[0]*s[1]-q[1]*s[0])/det;u=(q[0]*r[1]-q[1]*r[0])/det
    return (a[0]+t*r[0],a[1]+t*r[1]) if .001<t<.999 and .001<u<.999 else None
def graph(item,coords,x,y):
    import math
    c.saveState();c.translate(x,y)
    edges=item["edges"];assert len(edges)==item["resistors"] and len(coords)==len(item["volts"])
    for i,(v,w) in enumerate(edges):
        a,b=coords[v],coords[w];dist=math.dist(a,b);unit=((b[0]-a[0])/dist,(b[1]-a[1])/dist)
        for j,k in edges[:i]:
            if len({v,w,j,k})<4:continue
            p=cross(a,b,coords[j],coords[k])
            if p:
                line(p[0]-unit[0]*2.7,p[1]-unit[1]*2.7,p[0]+unit[0]*2.7,p[1]+unit[1]*2.7,colors.white,4)
        line(*a,*b,muted,.95)
    for v,(x0,y0) in enumerate(coords):
        c.setFillColor(accent if v in (0,1) else colors.white);c.setStrokeColor(accent if v in (0,1) else muted)
        c.setLineWidth(.9);c.circle(x0,y0,7.2,fill=1,stroke=1)
        center(x0,y0-2.7,str(v),"Helvetica-Bold",7.5,colors.white if v in (0,1) else ink)
    c.restoreState()

page(1,"The result")
txt(L,697,"Maximum resistance denominators",bold,23)
txt(L,666,"for 19 and 20 unit resistors",bold,23)
txt(L,634,"AJ Ghergich  ·  Math is Hard",reg,12)
txt(L,615,"AI-assisted research note    /    December 3, 2026","Helvetica",9,muted)
y=para(579,"<b>Abstract.</b> Write the effective resistance of a network of unit resistors as a fraction in lowest terms. We prove that the largest denominator is 22,233 for 19 resistors and 39,918 for 20. This settles the two values conjectured by Hugo Pfoertner in 2021 for OEIS A340708 [1]. Previously published circuits attain the values [3]. Our contribution is the upper bound over every allowed network and a Lean proof that checks both equalities.")
y=para(y-16,"A network has two distinct terminals. Each resistor must lie on a path between them that visits each junction at most once. Multiple resistors may join the same two junctions. For exactly <i>n</i> resistors, let <i>D(n)</i> be the set of reduced denominators that occur [2].")
y=formula(y-35,"max D(19) = 22,233        and        max D(20) = 39,918")
line(L,y-1,R,y-1);y=head(y-30,"Networks that attain the bounds")
graph(witnesses[0],layout[0],67,y-167);graph(witnesses[1],layout[1],328,y-167)
center(175,y-187,"19 resistors",bold,11);center(436,y-187,"20 resistors",bold,11)
center(175,y-207,"R = 10,039 / 22,233",italic,12,accent);center(436,y-207,"R = 23,629 / 39,918",italic,12,accent)
y=para(y-229,"<b>Figure 1.</b> Each line represents one unit resistor. Numbered circles are junctions. The green terminals are 1 and 0. Where lines cross without a circle, they do not connect. Node labels agree with the witness data [3].",size=9.2,leading=13,col=muted)
end(y)

page(2,"From circuits to a finite proof")
y=head(696,"Why a denominator is bounded by a tree count")
y=para(y,"A spanning tree is a set of edges that connects all the used junctions without forming a cycle. Write <i>t(G)</i> for the number of spanning trees of a graph <i>G</i>. Parallel copies count as distinct edges. Choose terminal <i>b</i> as ground and send one unit of current into terminal <i>a</i> and out of <i>b</i>.")
y=para(y-10,"Let <i>L</i> be the network Laplacian. Its diagonal counts incident edges. Each off-diagonal entry is minus the number of edges between the two corresponding vertices. Write <i>M</i> for the matrix obtained by deleting the ground row and column. Kirchhoff’s current law gives <i>Mv = e</i><sub>a</sub> for the remaining potentials.")
y=para(y-10,"The matrix-tree theorem gives det(<i>M</i>) = <i>t(G)</i> &gt; 0. Cramer’s rule expresses the potential at <i>a</i> as an integer cofactor divided by det(<i>M</i>). This potential is the resistance. Reducing the fraction can only divide its denominator. Thus every possible denominator divides <i>t(G)</i>.")
y=head(y-38,"How the exhaustive check is made small")
y=para(y,"Let <i>S(m)</i> be the largest tree count among simple graphs with <i>m</i> edges and at least three incident edges at each vertex. Use zero if there is no such graph. Set <i>U(0) = U(1) = 1</i>. For <i>m</i> at least two, put")
y=formula(y-29,"U(m) = max { S(m), U(m − 1) + U(m − 2) }.")
y=para(y,"This bounds the tree count of every connected loopless multigraph on <i>m</i> edges. For a parallel pair, split the trees according to whether they contain one chosen edge. Deletion leaves <i>m − 1</i> edges. Contraction turns its parallel mate into a loop, leaving at most <i>m − 2</i> usable edges. At a leaf the incident edge is forced. At a vertex with two distinct neighbours, contract one incident edge or delete it. In the deletion case the other edge is forced, provided the graph stays connected. These cases cover every graph outside the simple class defining <i>S(m)</i>.")
y=para(y-12,"The independent census gives <i>U(17) = 7,168</i>, <i>U(18) = 12,584</i> and <i>U(19) = 22,720</i>. The resulting bounds for parallel edges and low-degree vertices are 19,752 and 35,304. Each is below its target. Only simple graphs of minimum degree three can attain or exceed either record.")
y=para(y-12,"For all such simple graphs the number <i>v</i> of vertices satisfies 3<i>v</i> ≤ 2<i>m</i> and <i>m</i> ≤ <i>v(v − 1)/2</i>. Enumerating each feasible size through 20 edges gives 744,328 graphs up to renaming vertices. An independent count of labelled graphs verifies coverage at all 51 sizes. The results at the two target sizes are on page 3.")
end(y)

page(3,"The ten graphs and the Lean proof")
y=head(696,"The ten graphs requiring terminal checks")
y=para(y,"Of the 132,184 simple graphs in the 19-edge census and the 568,636 in the 20-edge census, ten had enough trees to reach their target. For each, the table gives the maximum reduced denominator over all unordered pairs of distinct vertices.")
top=y-26
for m,x in [(19,L),(20,317)]:
    txt(x,top,f"{m} resistors",bold,12,accent);line(x,top-8,x+232,top-8)
    txt(x,top-25,"Spanning trees","Helvetica-Bold",9,muted);txt(x+111,top-25,"Largest denominator","Helvetica-Bold",9,muted)
    group=sorted([r for r in survivors if int(r["m"])==m],key=lambda r:int(r["trees"]))
    for idx,row in enumerate(group):
        yy=top-47-20*idx
        is_hit=int(row['max_denominator']) in (22233,39918)
        for dx,key in [(0,"trees"),(111,"max_denominator")]:
            txt(x+dx,yy,f"{int(row[key]):,}",bold if is_hit else reg,11,accent if is_hit else ink)
y=top-169
y=para(y,"The six 19-edge graphs contribute 270 pairs. The four 20-edge graphs contribute 200. Unit-current voltage equations determine each fraction exactly. The graph with the most trees need not give the largest denominator. For example, the 20-edge graph with 40,960 trees has largest denominator just 20.")
y=head(y-36,"What Lean checks")
y=para(y,"The formal proof uses a second route for covering all graphs. It groups them by degree list, which records the number of resistors at each junction. Deleting or contracting edges gives bounds for smaller lists. Lean checks a table of 11,264 entries. For 36 degree lists it also checks a finite search that reaches 36,153 completed graph representatives. A branch can be pruned by its degree counts or by an explicit change of labels. Lean verifies that the latter sends every completion to a smaller code.")
y=para(y-10,"Only three degree lists can contain a graph at or above either threshold. At 19 edges the list has two vertices of degree 3 and eight of degree 4. At 20 edges the two possibilities are ten vertices of degree 4, or four of degree 3 and seven of degree 4. On the ten surviving graphs, integer voltage assignments certify the terminal fractions. The lower witnesses in Figure 1 complete both maximum claims.")
y=para(y-12,"The Lean kernel checks the finite computations as part of the proof. The final theorem depends only on the standard axioms <font name='Courier'>propext</font>, <font name='Courier'>Classical.choice</font> and <font name='Courier'>Quot.sound</font>. The first value of <i>n</i> for which maximum numerator and denominator differ is a separate question and remains outside this result.",size=9.6,leading=14)
end(y)

page(4,"Reproduction, contributions and sources")
y=head(696,"Reproducing the result")
y=para(y,"The companion Lean package pins Lean 4.27.0 and its Mathlib revision. From the packaged result directory, run the following command. It checks the proof in dependency order and reports the assumptions of the final theorem.")
y-=22;txt(L,y,"sh verify.sh","Courier-Bold",11,accent);y-=21
y=para(y,"The final declaration is <font name='Courier'>OMA.S_oeis_a340708.main</font>. Its two conjuncts each assert a greatest element. This includes both an attaining circuit and a bound for every admissible circuit. To trace a particular part of the argument, start with these source files.")
for name,role in [("Statement.lean","Network definition and the reduced denominator set."),("Bridge.lean","Original circuit equations and the tree-count bound."),("DPSound.lean","Proof that the degree-list bounds apply to all graphs."),("EnumSound.lean / EnumSem.lean","Graph search, relabelling and terminal certificates."),("Lower.lean / Main.lean","Attainment and the two complete maximum statements.")]:
    y-=17;txt(L,y,name,"Courier",8.4);txt(241,y,role,reg,8.8)
y=head(y-39,"Contributions and prior work")
y=para(y,"Rainer Rosenthal created A340708. Hugo Pfoertner proposed both values on April 19, 2021 [1]. Zhao Hui Du supplied counts of distinct resistances [2]. The contributor retiredrats gave the catalog’s Lean statement [4]. Air-crypto supplied both attaining circuits and their Lean checks [3]. Carles Marín Muñoz studied the related problem of maximizing spanning trees [5].")
y=para(y-10,"AJ Ghergich directed the Math is Hard project. Codex with GPT-6.2 Astra developed and checked the exhaustive upper bounds. Claude Code with Fable 5.2 produced the kernel-checked upper bounds and assembled the final proof. This explanatory note was prepared with AI assistance.")
y=head(y-34,"References")
refs=[
 ("1","OEIS Foundation. A340708, maximum denominator of network resistances. Rosenthal and Pfoertner.","https://oeis.org/A340708"),
 ("2","OEIS Foundation. A337517, distinct resistances for exactly n unit resistors.","https://oeis.org/A337517"),
 ("3","Air-crypto. Explicit witnesses and reduction for A340708. Left to Solve, PR 175551.","https://github.com/lefttosolve2/open-math-agents/pull/175551"),
 ("4","retiredrats. Formal statement of the two denominator conjectures. Left to Solve, PR 121225.","https://github.com/lefttosolve2/open-math-agents/pull/121225"),
 ("5","C. Marín Muñoz. Maximum number of spanning trees of a multigraph with m edges. Zenodo, 2026.","https://doi.org/10.5281/zenodo.24561280")]
for num,desc,url in refs:
    y=para(y,f"<b>[{num}]</b> <link href='{url}' color='#006655'>{escape(desc)}</link>",size=9.2,leading=13)-5
end(y);c.save()
