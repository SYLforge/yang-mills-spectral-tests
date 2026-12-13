"""Typeset the review notes with Tectonic, ReportLab and pypdf.

Use Python 3.12. Pass --scratch and --output to keep generated files separate.
The build works on copies of the TeX files in a dedicated scratch directory.
"""
from argparse import ArgumentParser
import io
import os
from pathlib import Path
import re
from shutil import copyfile
import subprocess

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas
from pypdf import PdfReader, PdfWriter


HERE = Path(__file__).resolve().parent
TITLES = {
    "energy-density": ("Relativistic field theory", "A sharp mass-gap test using the local energy density"),
    "finite-samples": ("Spectral analysis", "What finite energy-density data can say about a mass gap"),
    "gauge-cuts": ("Lattice gauge theory", "Gauge cuts and the SU(2) Wilson measure"),
    "translations": ("Thermal traces", "One spatial translation as a test of a continuum gap"),
    "rotor": ("Hamiltonian lattice theory", "A gap and static confinement for SU(2) rotors"),
    "entropy": ("Statistical mechanics", "A transfer gap with residual entropy"),
    "exterior": ("Transfer operators", "Exterior powers and gaps above a finite band"),
    "one-box": ("Information and gauge fields", "An information test on one Wilson torus"),
    "loop-frame": ("Wilson lattice theory", "A loop bound for four-dimensional SU(2) Wilson theory"),
    "log-time": ("Spectral counting", "A logarithmic-time test for a gap in a relativistic limit"),
    "six-tori": ("Transfer matrices", "Six tori and a bound on the number of vacuum phases"),
    "center-area": ("Center symmetry", "From low thermal rank to an area law in pure Wilson theory"),
    "su3-angle": ("Strong coupling", "A two-link bound and an area law for SU(3) Wilson theory"),
    "one-layer": ("Center symmetry", "Static and winding energies from one temporal layer"),
    "fixed-exterior": ("Gibbs measures", "Wilson measures with arbitrary exterior links"),
    "wires": ("SU(2) lattice theory", "Open paths and winding loops in an SU(2) transfer"),
    "xy-transfer": ("Compact U(1)", "Electric flux and the XY correlation length"),
    "spin-response": ("Continuous spins", "Two rotation tests for magnetic order and spin stiffness"),
    "anisotropic": ("Electric sectors", "Eight low states on an anisotropic SU(2) Wilson lattice"),
    "finite-loss": ("Spectral theory", "How many exceptions can a relativistic gap test tolerate?"),
    "checkerboard": ("Spatial sampling", "A sharp sampling threshold for the Wilson stress trace"),
    "log-rank": ("Mass-gap criteria", "Spatial rank at logarithmic time and a relativistic mass gap"),
    "neutral": ("Weak coupling", "Local neutral excitations at weak coupling in Wilson lattice gauge theory"),
    "periodic": ("Periodic gauge fields", "The low spectrum of a periodic Wilson lattice at fixed spatial size"),
    "electric": ("Electric flux", "The electric-flux exponent and sector ratios in a periodic Wilson box"),
    "perimeter": ("Wilson loops", "A perimeter bound and a local Maxwell limit for four-dimensional Wilson loops"),
    "torons": ("Finite volume", "Logarithmic corrections and the law of a full-period loop in SU(2) lattice theory"),
    "stacks": ("Concentration", "Simultaneous fluctuations of parallel rectangles in Wilson lattice theory"),
    "static": ("Static charges", "Static charge energies and an upper bound on the Wilson area coefficient"),
    "coulomb": ("Lattice force", "A Coulomb force limit from the four-dimensional Wilson measure"),
    "columns": ("Joint diffusion", "A conditional diffusion limit for Wilson lines and a threshold for continuous paths"),
    "grid-law": ("Wilson grids", "Joint holonomies on a Wilson grid and the leading perimeter coefficient"),
    "grid-information": ("Information", "A plaquette approximation and a sharp test for sparse Wilson observations"),
    "tube-response": ("Conditional variance", "A sign change in the first correction to conditional Wilson link fluctuations"),
    "magnetic-rank": ("Magnetic fields", "Unit-length spin fields in a magnetic flux and the cost of a finite component count"),
    "gl-response": ("Superconductivity", "Magnetic response of a multicomponent Ginzburg-Landau condensate"),
    "flux-crossover": ("Magnetic response", "From imposed flux to a variable magnetic field in the large-component limit"),
    "flux-entry": ("Superconductivity", "Entry of magnetic flux in a symmetric multicomponent condensate"),
    "tube-centers": ("Wilson rectangles", "A smaller error in the perimeter law for four-dimensional Wilson rectangles"),
    "face-alignment": ("Joint fluctuations", "Estimating an adjoint Wilson link from two neighboring spatial slices"),
    "layer-screening": ("Conditional screening", "Screening of fluctuations on one conditional layer of Wilson theory"),
    "color-schedule": ("Conditional dynamics", "Scheduling heatbaths and reflections on a conditional Wilson layer"),
    "random-gap": ("Randomized updates", "Random reflection counts for two-color Gaussian sampling"),
    "ward-flow": ("Neutral excitations", "A field-dependent variation for low neutral energies in Wilson theory"),
    "finite-range": ("Weak coupling", "Local Maxwell fields and neutral energies on growing Wilson boxes"),
    "odd-arcs": ("Wilson curvature", "Time reversal and the Maxwell limit of four-dimensional Wilson curvature"),
}
INK, SEA, MUTED, WARM, RULE = "#172E43", "#11675E", "#465C6E", "#AF5014", "#ABC0C8"


def label(c, x, y, text, size=9, color=INK, font="Helvetica", anchor="left"):
    c.setFont(font, size)
    c.setFillColor(HexColor(color))
    {"left": c.drawString, "right": c.drawRightString,
     "center": c.drawCentredString}[anchor](x, y, text)


def geometry(path):
    """Two causal diamonds and a central section of their time-tau slice."""
    c = Canvas(str(path), pagesize=(500, 193), invariant=1)
    c.setTitle("The spectral hole and the wave equation")
    c.setAuthor("")
    c.setLineJoin(1)
    c.setLineCap(1)
    label(c, 5, 181, "A    FREQUENCY PLANE", 9, MUTED, "Helvetica-Bold")
    label(c, 265, 181, "B    SECTION AT THE TEST TIME", 9, MUTED, "Helvetica-Bold")
    # a=.55, S=1.5, tau=1, c=2.3, B=.4, L=2.55
    def pt(q,w):
        return 123+39*q, 62+39*w

    def line(x, y, color, width=.8, dash=()):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        c.setDash(list(dash))
        c.line(*x, *y)

    def path_fill(points, color):
        p = c.beginPath()
        p.moveTo(*points[0])
        for xy in points[1:]:
            p.lineTo(*xy)
        p.close()
        c.setFillColor(HexColor(color))
        c.drawPath(p, stroke=0, fill=1)

    def point(xy, color=INK):
        c.setFillColor(HexColor(color))
        c.circle(*xy, 2.2, stroke=0, fill=1)

    path_fill([pt(-2.76,2.55),pt(2.76,2.55),pt(2.76,-1.18),pt(1.58,-1.18),
               pt(0,.4),pt(-1.58,-1.18),pt(-2.76,-1.18)], "#EEF4F5")
    for sign in (-1,1):
        p0 = pt(1.5*sign,-.95)
        p1 = pt(2.375*sign,-.075)
        p2 = pt(0,2.3)
        p3 = pt(-.875*sign,1.425)
        path_fill([p0,p1,p2,p3],"#CAE6DF")
    line(pt(-2.75,0),pt(2.75,0),RULE)
    line(pt(0,-1.18),pt(0,2.72),RULE)
    line(pt(-2.73,2.55),pt(2.73,2.55),MUTED,.65,(3,2))
    label(c, 7, 158,"L",10,INK,"Times-Italic")
    for sign in (-1,1):
        line(pt(0,.4),pt(1.58*sign,-1.18),MUTED,.65,(3,2))
        p0,p1,p2,p3 = (pt(1.5*sign,-.95),pt(2.375*sign,-.075),pt(0,2.3),
                       pt(-.875*sign,1.425))
        for a,b in ((p0,p1),(p1,p2),(p2,p3),(p3,p0)):
            line(a,b,SEA,.8)
        line(p0,p2,SEA,1.6,(4,2))
        point(p0)
    point(pt(0,2.3))
    point(pt(0,0), WARM)
    for sign in (-1,1):
        line(pt(0,0),pt(sign,1),WARM,1)
    line(pt(-1,1),pt(1,1),WARM,2.2)
    label(c, 47, 18,"P-",10,INK,"Helvetica-Oblique")
    label(c, 188, 18,"P+",10,INK,"Helvetica-Oblique")
    label(c, 132, 151,"Q",10,INK,"Times-Italic")
    label(c, 114, 49,"0",9,WARM)
    point(pt(0,.4), MUTED)
    label(c, 233, 58,"q",11,INK,"Times-Italic")
    line((250,8),(250,169),RULE,.65)

    # In a section of v=0 the two green regions are discs of radius 1.95
    # clipped to the past of Q, a disc of radius 1.3.
    x,y,r = 383,94,49
    c.saveState()
    mask = c.beginPath()
    mask.circle(x,y,r*1.3)
    c.clipPath(mask,stroke=0,fill=0)
    c.setFillColor(HexColor("#EEF4F5"))
    c.circle(x,y,r*1.3,fill=1,stroke=0)
    for sign in (-1,1):
        c.setFillColor(HexColor("#CAE6DF"))
        c.circle(x+sign*1.5*r,y,1.95*r,fill=1,stroke=0)
    c.setLineWidth(.8)
    c.setDash([4,2])
    c.setStrokeColor(HexColor(SEA))
    for sign in (-1,1):
        c.circle(x+sign*1.5*r,y,1.95*r)
    c.restoreState()
    line((x-93,y),(x+93,y),RULE,.7)
    line((x,y-72),(x,y+72),RULE,.7)
    c.setStrokeColor(HexColor(SEA))
    c.setLineWidth(1)
    c.circle(x,y,1.3*r)
    c.setStrokeColor(HexColor(WARM))
    c.setLineWidth(1.9)
    c.circle(x,y,r)
    point((x,y),WARM)
    line((x,y),(x+39.2,y+29.4),WARM,1)
    label(c,x-3,y+74,"u",10,INK,"Times-Italic")
    label(c,x+96,y-3,"q",10,INK,"Times-Italic")
    for sign in (-1,1):
        point((x+sign*1.5*r,y),SEA)
    label(c,x-81,y-14,"-S",9,SEA,"Times-Italic")
    label(c,x+70,y-14,"S",9,SEA,"Times-Italic")
    label(c,x,9,"The orange circle is strictly covered.",9,MUTED,anchor="center")
    c.showPage()
    c.save()


def seam_diagram(path):
    """A one-dimensional spatial section of both temporal seams."""
    c = Canvas(str(path), pagesize=(500, 138), invariant=1)
    c.setTitle("Oppositely shifted temporal links")
    c.setAuthor("")
    c.setLineCap(1)
    def stroke(x,y,u,v,color,width,dash=()):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        c.setDash(list(dash))
        c.line(x,y,u,v)
    for i,(start,direction) in enumerate(((16,1),(274,-1))):
        label(c,start,124,("FIRST SEAM    /    +1","REFLECTED SEAM    /    -1")[i],
              9,SEA,"Helvetica-Bold")
        points=[start+j*51 for j in range(5)]
        for y in (36,96):
            stroke(points[0],y,points[-1],y,RULE,.8)
        for j,x in enumerate(points):
            stroke(x,36,x,96,MUTED,1.3,(3,2))
            target=j+direction
            if 0<=target<len(points):
                stroke(x,36,points[target],96,WARM,1.5)
            for y in (36,96):
                c.setFillColor(HexColor(INK))
                c.circle(x,y,2.4,fill=1,stroke=0)
            label(c,x,22,["x-2","x-1","x","x+1","x+2"][j],8,MUTED,anchor="center")
    stroke(250,21,250,132,RULE,.6)
    stroke(74,5,98,5,MUTED,1.25,(3,2))
    label(c,106,2,"Ordinary temporal link",9,MUTED)
    stroke(288,5,312,5,WARM,1.55)
    label(c,320,2,"Shifted temporal link",9,MUTED)
    c.showPage()
    c.save()


def cut_diagram(path):
    """Planar section of the three disjoint link boundaries."""
    c = Canvas(str(path), pagesize=(500, 148), invariant=1)
    c.setTitle("Three gauge cuts")
    c.setAuthor("")
    c.setLineCap(1)
    x, y = (0,0), (1,0)
    trees = [{x}, {y}, {x,(-1,0),(0,1),(0,-1)}]
    colors = [SEA, WARM, "#514785"]
    dashes = [(), (5,2), (1,3)]
    def pos(p):
        return 104+p[0]*42, 74+p[1]*32

    def segment(a,b,color,width,dash=()):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        c.setDash(list(dash))
        c.line(*a,*b)

    pts = [(i,j) for i in range(-2,3) for j in range(-2,3)]
    counts = [0,0,0]
    for a in pts:
        for b in ((a[0]+1,a[1]),(a[0],a[1]+1)):
            if b not in pts:
                continue
            segment(pos(a),pos(b),"#CEDADF",.65)
            if (a,b)==(x,y):
                segment(pos(a),pos(b),INK,2.7)
                continue
            hits = [j for j,s in enumerate(trees) if (a in s)!=(b in s)]
            if hits:
                j, = hits
                counts[j] += 1
                segment(pos(a),pos(b),colors[j],2.8,dashes[j])
    if counts != [3,3,9]:
        raise ValueError("wrong planar cut")
    for p in pts:
        c.setFillColor(HexColor(INK if p in trees[2] or p==y else MUTED))
        c.circle(*pos(p), 2.75 if p in (x,y) else 1.55,stroke=0,fill=1)
    label(c,94,80,"x",11,INK,"Times-Italic")
    label(c,151,80,"y",11,INK,"Times-Italic")
    label(c,122,81,"i",11,INK,"Times-Italic")
    segment((211,10),(211,137),RULE,.6)
    label(c,232,124,"THREE CUTS IN A PLANAR SECTION",10,INK,"Helvetica-Bold")
    names = ["Boundary of x, excluding i", "Boundary of y, excluding i",
             "Boundary of the tree at x, excluding i"]
    for j,name in enumerate(names):
        v = 100-23*j
        segment((233,v),(266,v),colors[j],2.8,dashes[j])
        label(c,278,v-3,name,10,INK)
    label(c,232,24,"The full cubic lattice gives 5, 5 and 25 links.",10,MUTED)
    label(c,232,10,"The black link i belongs to none of the cuts.",10,MUTED)
    c.showPage()
    c.save()


def stripes(path):
    """Example configurations of the two hard-constraint sectors."""
    c = Canvas(str(path), pagesize=(500, 137), invariant=1)
    c.setTitle("Colors in two orientations")
    c.setAuthor("")
    for sector in range(2):
        cols = ["#B4DCD3","#F2D0AE","#B9CCDF"]
        v=[0,2,0,1,1,0,2,0] if sector==0 else [1,2,1,0]
        x=7+258*sector
        label(c,x,123,("AXIS 1    /    INDEPENDENT COLUMNS",
                        "AXIS 2    /    INDEPENDENT ROWS")[sector],
              10,SEA,"Helvetica-Bold")
        for i in range(8):
            for j in range(4):
                k=v[(i,j)[sector]]
                a,b=x+i*28,25+j*22
                c.setFillColor(HexColor(cols[k]))
                c.rect(a,b,26.8,20.8,stroke=0,fill=1)
                label(c,a+13.4,b+7.2,str(k+1),10,INK,"Helvetica", "center")
        label(c,x,8,("8 columns with 3 colors each",
                     "4 rows with 3 colors each")[sector],9,MUTED)
    c.showPage()
    c.save()


def bands(path):
    """Two-dimensional section used by the rank-two extension lemma."""
    c = Canvas(str(path), pagesize=(500, 136), invariant=1)
    c.setTitle("Extending a rank-two test")
    c.setAuthor("")
    c.setLineCap(1)
    def line(a,b,u,v,color,width=.8,pattern=()):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        c.setDash(list(pattern))
        c.line(a,b,u,v)
    def point(x,y,sym):
        c.setFillColor(HexColor(SEA if sym==0 else WARM))
        if sym==0:
            c.circle(x,y,3.5,stroke=0,fill=1)
        else:
            c.rect(x-3,y-3,6,6,stroke=0,fill=1)

    label(c,3,123,"RANK TWO    /    ONE DOUBLING STEP",10,INK,"Helvetica-Bold")
    line(250,6,250,129,RULE,.6)
    for row in (1,2,3):
        y=12+29*row
        label(c,15,y-3,("s","2s","3s")[row-1],9,INK,anchor="right")
        line(25,y,238,y,RULE,.5)
        point(39,y,1)
    for j in range(10):
        point(67+56*j/9,41,0)
    line(128,41,235,41,SEA,1.4,(4,2))
    line(230,45,235,41,SEA,1.4)
    line(230,37,235,41,SEA,1.4)
    for x,t in ((39,"s"),(67,"2s"),(123,"4s"),(235,"8s")):
        label(c,x,21,t,9,INK,anchor="center")
    label(c,134,6,"Length on axis j",9,MUTED,anchor="center")
    label(c,269,117,"All other lengths stay fixed.",10,INK,"Helvetica-Bold")
    point(274,94,0)
    label(c,285,91,"Ten samples along axis j",10,INK)
    point(274,73,1)
    label(c,285,70,"Three transverse checks with j as time",10,INK)
    label(c,269,43,"Horizontal coordinates are the side lengths on j.",9.4,MUTED)
    label(c,269,29,"Vertical coordinates give the lengths on i.",9.4,MUTED)
    label(c,269,15,"The estimate extends from 4s to 8s.",9.4,MUTED)
    c.showPage()
    c.save()


def two_circles(path):
    """Two successor maps, drawn on the same eight time slices."""
    import math
    c=Canvas(str(path),pagesize=(500,148),invariant=1)
    c.setAuthor("")
    c.setTitle("Cutting and rejoining a time circle at two seams")
    c.setLineCap(1)
    c.setLineJoin(1)
    label(c,5,136,"A    LONG CIRCLE",9,MUTED,"Helvetica-Bold")
    label(c,250,136,"B    RECONNECTED CIRCLES",9,MUTED,"Helvetica-Bold")
    def line(u,v,color,w=1):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(w)
        c.line(*u,*v)
    def arrow(u,v,color,w=1):
        line(u,v,color,w)
        dx,dy=v[0]-u[0],v[1]-u[1]
        length=math.hypot(dx,dy)
        x,y=dx/length,dy/length
        for s in (-1,1):
            line((v[0]-6*x+3*y*s,v[1]-6*y-3*x*s),v,color,w)
    for offset,swapped in ((116,False),(365,True)):
        pos=[]
        for j in range(8):
            t=math.pi*(.625-.25*j)
            pos.append((offset+67*math.cos(t),68+49*math.sin(t)))
        for i in range(8):
            u=pos[i]
            v=pos[(i+1+(4 if i in (0,4) and swapped else 0))%8]
            dx,dy=v[0]-u[0],v[1]-u[1]
            scale=9/math.hypot(dx,dy)
            key=i in (0,4)
            arrow((u[0]+scale*dx,u[1]+scale*dy),(v[0]-scale*dx,v[1]-scale*dy),
                  WARM if key else SEA,1.75 if key else 1.05)
        for i,(x,y) in enumerate(pos):
            c.setFillColor(HexColor(INK))
            c.circle(x,y,7,stroke=0,fill=1)
            label(c,x,y-3.15,str(i),9,"#FFFFFF","Helvetica-Bold","center")
        if swapped:
            for delta in (-43,43):
                label(c,offset+delta,65,"L",12,SEA,"Times-Italic","center")
        else:
            label(c,offset,65,"2L",12,SEA,"Times-Italic","center")
    arrow((211,68),(267,68),MUTED,1.05)
    label(c,239,78,"Swap exits",9,MUTED,anchor="center")
    label(c,239,49,"at 0 and 4",9,MUTED,anchor="center")
    c.showPage()
    c.save()


def routes(path):
    """Two pairings of four ends at the same vertex."""
    c=Canvas(str(path),pagesize=(500,144),invariant=1)
    c.setAuthor("")
    c.setTitle("Reading the same eight links as different circuits")
    c.setLineJoin(1)
    c.setLineCap(1)
    c.setStrokeColor(HexColor(RULE))
    c.setLineWidth(.6)
    c.line(249,5,249,141)
    for j,(x,text) in enumerate(((122,"A    TWO CIRCUITS"),(373,"B    ONE CIRCUIT"))):
        y=63
        label(c,x-110,130,text,10,MUTED,"Helvetica-Bold")
        c.setFillColor(HexColor("#EDF4F5"))
        c.circle(x,y,21,stroke=0,fill=1)
        for q in (-1,1):
            color=SEA if q<0 or j else WARM
            c.setStrokeColor(HexColor(color))
            c.setLineWidth(2.)
            p=c.beginPath()
            p.moveTo(x-13*q,y)
            for a,b in ((-51,0),(-51,51),(0,51),(0,13)):
                p.lineTo(x+a*q,y+b*q)
            c.drawPath(p)
            p=c.beginPath()
            p.moveTo(x,y+13*q)
            w=(1 if j else -1)*q
            p.curveTo(x,y+6*q,x+6*w,y,x+13*w,y)
            c.drawPath(p)
            for a,b in ((-51,0),(-51,51),(0,51)):
                c.setFillColor(HexColor(INK))
                c.circle(x+a*q,y+b*q,2.5,fill=1,stroke=0)
    c.showPage()
    c.save()


def width_change(path):
    """Spatial sections for the three applications of the crossing estimate."""
    c=Canvas(str(path),pagesize=(500,130),invariant=1)
    c.setAuthor("")
    c.setTitle("Increasing the spatial lengths at fixed time three")
    c.setLineJoin(1)
    c.setLineCap(1)
    for j in range(4):
        x,y=20+125*j,30
        a,b,d=[6 if k<j else 4 for k in range(3)]
        def point(p,q,r):
            return x+9*p+4.5*q,y+3*q+9*r
        for verts,fill in (
              ([(0,0,0),(a,0,0),(a,0,d),(0,0,d)],"#E7F2F0"),
              ([(a,0,0),(a,b,0),(a,b,d),(a,0,d)],"#B9DCD4"),
              ([(0,0,d),(0,b,d),(a,b,d),(a,0,d)],"#F0F5F7")):
            c.setStrokeColor(HexColor(SEA))
            c.setFillColor(HexColor(fill))
            c.setLineWidth(.8)
            p=c.beginPath()
            p.moveTo(*point(*verts[0]))
            for v in verts[1:]:
                p.lineTo(*point(*v))
            p.close()
            c.drawPath(p,stroke=1,fill=1)
        c.setStrokeColor(HexColor(WARM))
        c.setLineWidth(2.5)
        if j:
            v1,v2=[((0,0,0),(a,0,0)),((a,0,0),(a,b,0)),
                   ((0,0,0),(0,0,d))][j-1]
            c.line(*point(*v1),*point(*v2))
        label(c,x+38,9,f"{a}  x  {b}  x  {d}",10.4,INK,"Helvetica-Bold","center")
        if j<3:
            c.setStrokeColor(HexColor(MUTED))
            c.setLineWidth(1.)
            c.line(x+91,60,x+112,60)
            c.line(x+108,64,x+112,60)
            c.line(x+108,56,x+112,60)
    c.showPage()
    c.save()


def windows(path):
    """Four identical windows and a remainder in one spatial projection."""
    c = Canvas(str(path), pagesize=(500,125),invariant=1)
    c.setAuthor("")
    c.setTitle("Independent choices in four equal intervals")
    label(c,7,112,"SPACE",9,MUTED,"Helvetica-Bold")
    label(c,484,112,"one choice per window",9,SEA,"Helvetica","right")
    for i,s in enumerate((-8,10,0,-4)):
        x=7+108*i
        c.setFillColor(HexColor("#F2F6F7"))
        c.setStrokeColor(HexColor(RULE))
        c.rect(x,65,108,35,stroke=1,fill=1)
        c.setFillColor(HexColor("#BFDFD8"))
        c.rect(x+40.5,65.5,27,34,stroke=0,fill=1)
        c.setStrokeColor(HexColor(SEA))
        c.setLineWidth(1.)
        c.line(x+54+s,82,x+54+s,38)
        c.setFillColor(HexColor(SEA))
        c.circle(x+54+s,82,3.4,stroke=0,fill=1)
        c.setFillColor(HexColor(WARM))
        c.circle(x+54+s,38,3.4,stroke=0,fill=1)
        label(c,x+54,8,"window "+str(i+1),9,INK,"Helvetica","center")
    c.setStrokeColor(HexColor(RULE))
    c.rect(439,65,48,35,stroke=1,fill=0)
    label(c,463,79,"rest",9,MUTED,"Helvetica","center")
    c.setDash([2,2])
    c.line(7,38,487,38)
    label(c,487,23,"same time slab",9,WARM,"Helvetica","right")
    c.showPage()
    c.save()


def growing_gaps(path):
    c = Canvas(str(path),pagesize=(500,110),invariant=1)
    c.setAuthor("")
    c.setTitle("Moving two isolated blocks independently")
    for y,u,v in ((74,0,0),(25,16,-10)):
        label(c,3,y-3,"before" if y==74 else "after",9,MUTED,"Helvetica-Bold")
        xl,xr=185+u,330+v
        c.setStrokeColor(HexColor(RULE))
        c.line(53,y,486,y)
        for x,w in ((58,40),(xl,24),(xr,24),(455,29)):
            c.setFillColor(HexColor(SEA if w==24 else INK))
            c.rect(x,y-9,w,18,fill=1,stroke=0)
        for x,t in zip([(98+xl)/2,(xl+24+xr)/2,(xr+24+455)/2],
                       ["a","b","c"] if y==74 else ["a + u","b + v - u","c - v"]):
            label(c,x,y+6,t,11,INK,"Times-Italic","center")
    c.setDash([3,2])
    c.setStrokeColor(HexColor(WARM))
    c.setLineWidth(1.2)
    for x,w in ((197,16),(342,-10)):
        c.line(x,64,x+w,35)
        label(c,x-12 if w>0 else x+6,47,"u" if w>0 else "v",12,WARM,"Times-Italic")
    c.showPage()
    c.save()


def corners(path):
    c=Canvas(str(path),pagesize=(500,133),invariant=1)
    c.setTitle("The measured shapes and an extrapolation")
    c.setAuthor("")
    label(c,5,121,"A   MEASURED BOXES",8.8,MUTED,"Helvetica-Bold")
    label(c,236,121,"B   LENGTHS CONTROLLED BY INTERPOLATION",8.8,MUTED,"Helvetica-Bold")
    c.setStrokeColor(HexColor(RULE))
    c.line(218,6,218,128)
    for x,y,a,b in [(12,22,1,1),(58,22,1,3),(103,22,3,3),(119,79,2,2)]:
        c.setStrokeColor(HexColor(SEA if a!=2 else WARM))
        c.setFillColor(HexColor("#DCEFEB" if a!=2 else "#FFE7D3"))
        c.rect(x,y,16*a,16*b,fill=1,stroke=1)
        if a==2:
            label(c,x+38,y+12,"center",9,WARM)
        else:
            label(c,x+a*8,7,f"{a} x {b}",9,INK,"Helvetica","center")
    org,bas,s=264,21,40
    c.setFillColor(HexColor("#DCEFEB"))
    c.setStrokeColor(HexColor(SEA))
    c.rect(org,bas,2*s,2*s,fill=1,stroke=1)
    c.setFillColor(HexColor("#EFF4F6"))
    c.setStrokeColor(HexColor(RULE))
    c.rect(org+2*s,bas,3*s,2*s,fill=1,stroke=1)
    for j in range(3):
        y=bas+j*s
        c.line(org,y,org+5*s,y)
        label(c,org-11,y-3,str(1+j),9,MUTED,"Helvetica","right")
    for i in range(6):
        x=org+i*s
        c.line(x,bas,x,bas+2*s)
        label(c,x,7,str(i+1),9,MUTED,"Helvetica","center")
        for j in range(3):
            y=bas+j*s
            center=(i==1 and j==1)
            endpoint=(i in (0,2) and j in (0,2))
            c.setFillColor(HexColor(WARM if center else SEA if endpoint else MUTED))
            c.circle(x,y,3.5 if center or endpoint else 1.4,stroke=0,fill=1)
    label(c,404,77,"extension",9,MUTED,"Helvetica","center")
    c.setStrokeColor(HexColor(INK))
    c.line(363,42,444,42)
    c.line(439,39,444,42)
    c.line(439,45,444,42)
    c.showPage()
    c.save()


def area_scale(path):
    c=Canvas(str(path),pagesize=(500,115),invariant=1)
    c.setAuthor("")
    c.setTitle("Two transverse extensions and two increases in the plane")
    label(c,6,101,"A    TRANSVERSE LENGTHS",9,MUTED,"Helvetica-Bold")
    label(c,286,101,"B    PLANE LENGTHS",9,MUTED,"Helvetica-Bold")
    c.setLineWidth(0.7)
    c.setStrokeColor(HexColor(RULE))
    c.line(266,8,266,104)
    c.line(15,51,250,51)
    c.setFillColor(HexColor("#C6E0DD"))
    c.rect(48,43,198,16,fill=1,stroke=0)
    for i in range(1,9):
        x=15+(i-1)*33
        c.line(x,42,x,61)
        label(c,x,30,str(i),9,INK,"Helvetica","center")
    for x in (15,114):
        c.setStrokeColor(HexColor(WARM))
        c.setLineWidth(3.5)
        c.line(x,43,x,62)
    label(c,13,75,"input",9,WARM,"Helvetica")
    label(c,114,75,"next input",9,WARM,"Helvetica","center")
    label(c,147,48,"available targets",8.4,SEA,"Helvetica-Bold")
    label(c,133,7,"units of the current transverse length",9,MUTED,"Helvetica","center")
    for x,w in ((307,29),(407,58)):
        c.setStrokeColor(HexColor(SEA))
        c.setFillColor(HexColor("#E4F2EE"))
        c.setLineWidth(1)
        c.rect(x,25,w,w,fill=1,stroke=1)
        label(c,x+w/2,9,"s" if w==29 else "2s",11,INK,"Times-Italic","center")
    c.line(436,25,436,83)
    c.line(407,54,465,54)
    c.setStrokeColor(HexColor(INK))
    c.line(354,47,389,47)
    c.line(383,42,389,47)
    c.line(383,52,389,47)
    c.showPage()
    c.save()


def su3_domain(path):
    c=Canvas(str(path),pagesize=(500,133),invariant=1)
    c.setAuthor("")
    c.setTitle("A diagonal section of the necessary inequalities and local interpolation")
    label(c,6,122,"A    TWO EQUAL LEADING VALUES",9,MUTED,"Helvetica-Bold")
    label(c,282,122,"B    A BOX IN TWO COORDINATES",9,MUTED,"Helvetica-Bold")
    def xy(a,u):
        return 19+31*a,62+7.1*u
    def region(verts,color):
        p=c.beginPath()
        p.moveTo(*xy(*verts[0]))
        for pair in verts[1:]:
            p.lineTo(*xy(*pair))
        p.close()
        c.setFillColor(HexColor(color))
        c.drawPath(p,fill=1,stroke=0)
    region([(0,0),(6.75,-6.75),(6.75,6.75)],"#F4DDC8")
    region([(0,0),(11/3,-11/3),(6.75,2.5),(6.75,6.75)],"#C8E6E1")
    c.setStrokeColor(HexColor(RULE))
    c.setLineWidth(.65)
    c.line(19,12,19,112)
    c.line(19,62,239,62)
    c.line(261,7,261,127)
    label(c,9,103,"u",10,INK,"Times-Italic")
    label(c,12,51,"0",8,MUTED)
    label(c,242,59,"a",11,INK,"Times-Italic")
    label(c,129,79,"retained",9,SEA,"Helvetica-Bold")
    label(c,181,30,"excluded",9,WARM,"Helvetica-Bold")
    label(c,130,5,"11/3",9,MUTED,"Helvetica","center")
    label(c,228,5,"27/4",9,MUTED,"Helvetica","center")
    c.setStrokeColor(HexColor(WARM))
    c.setLineWidth(1.3)
    c.line(*xy(11/3,-11/3),*xy(6.75,2.5))
    c.setStrokeColor(HexColor(SEA))
    c.setLineWidth(.9)
    c.rect(292,18,88,88)
    c.setStrokeColor(HexColor(RULE))
    c.setDash(2,2)
    c.line(292,18,380,106)
    c.line(292,106,380,18)
    for x,y in [(292,18),(380,18),(292,106),(380,106),(399,86)]:
        c.setFillColor(HexColor(SEA))
        c.circle(x,y,3,fill=1,stroke=0)
    for x,y in [(336,62),(399,53)]:
        c.setFillColor(HexColor(WARM))
        c.circle(x,y,3,fill=1,stroke=0)
    for y,t in [(83,"test the norm"),(72,"at each vertex"),(50,"fix one shift"),(39,"at the center")]:
        label(c,408,y,t,9,INK)
    c.showPage()
    c.save()


def layer_view(path):
    c=Canvas(str(path),pagesize=(500,163),invariant=1)
    c.setAuthor("")
    c.setTitle("A Wilson rectangle and a spin layer cut along a spatial plane")
    label(c,3,151,"A    CONDITION ON SPATIAL LINKS",9,MUTED,"Helvetica-Bold")
    label(c,260,151,"B    OPEN THE SPATIAL CIRCLE",9,MUTED,"Helvetica-Bold")
    c.setLineWidth(.6)
    c.setStrokeColor(HexColor(RULE))
    c.line(245,6,245,156)
    c.setFillColor(HexColor("#E4F2EE"))
    c.rect(21,76,196,24,fill=1,stroke=0)
    for j in range(5):
        y=28+24*j
        c.setStrokeColor(HexColor(MUTED))
        c.setLineWidth(.6)
        c.line(22,y,216,y)
        if j in (0,4):
            c.setStrokeColor(HexColor(INK))
            c.setLineWidth(2.2)
            c.line(42,y,188,y)
        if j<4:
            for x in [42,188]:
                c.setStrokeColor(HexColor(SEA))
                c.setLineWidth(2.7)
                c.line(x,y+1,x,y+23)
    label(c,115,85,"one pair of spins",9,SEA,"Helvetica-Bold","center")
    label(c,31,82,"X",11,INK,"Times-Italic")
    label(c,195,82,"Y",11,INK,"Times-Italic")
    label(c,115,11,"b spatial steps",9,MUTED,"Helvetica","center")
    label(c,115,133,"frozen transport",9,INK,"Helvetica","center")
    for x in [276,301,326,351,376,401,426,451,476]:
        c.setStrokeColor(HexColor(RULE))
        c.setLineWidth(.55)
        c.line(x,43,x,116)
        for y in (43,67,91,115):
            if x<476:
                seam=x in (276,451)
                c.setLineWidth(1.9 if seam else .7)
                c.setStrokeColor(HexColor(SEA if seam else RULE))
                c.line(x,y,x+25,y)
    for x in [276,301,326,351,376,401,426,451,476]:
        fixed=x in (276,476)
        c.setFillColor(HexColor(WARM if fixed else INK))
        for y in (43,67,91,115):
            c.circle(x,y,3.2 if fixed else 1.9,fill=1,stroke=0)
    label(c,276,128,"fixed",9,WARM,"Helvetica-Bold","center")
    label(c,476,128,"fixed",9,WARM,"Helvetica-Bold","center")
    label(c,376,128,"free spins",9,MUTED,"Helvetica","center")
    c.setStrokeColor(HexColor(SEA))
    c.setLineWidth(.8)
    c.line(301,30,451,30)
    for x in [301,451]:
        c.line(x,26,x,34)
    label(c,376,13,"L - 2 steps between sources",9,SEA,"Helvetica","center")
    c.showPage()
    c.save()


def wall_view(path):
    c=Canvas(str(path),pagesize=(500,147),invariant=1)
    c.setAuthor("")
    c.setTitle("Three edge classes at a wall and links near a fixed time end")
    label(c,4,135,"A    A BOX OF FREE VERTICES",9,MUTED,"Helvetica-Bold")
    label(c,263,135,"B    THE FIRST FIVE ROWS OF A SLAB",9,MUTED,"Helvetica-Bold")
    c.setStrokeColor(HexColor(RULE))
    c.setLineWidth(.6)
    c.line(245,7,245,138)
    c.setFillColor(HexColor("#E5F1EF"))
    c.rect(55,10,159,111,fill=1,stroke=0)
    for x in (31,70,109,148,187):
        c.line(x,28,x,104)
    for y in (28,66,104):
        c.line(31,y,187,y)
    for x,y,v,w,col in [(31,104,70,104,WARM),(70,66,109,66,SEA),(148,28,187,28,INK)]:
        c.setLineWidth(3)
        c.setStrokeColor(HexColor(col))
        c.line(x,y,v,w)
    for x in (31,70,109,148,187):
        for y in (28,66,104):
            c.setFillColor(HexColor(MUTED if x==31 else INK))
            c.circle(x,y,2.7,stroke=0,fill=1)
    for x,y,v,col in [(51,112,"0",WARM),(90,74,"1",SEA),(167,36,"2",INK)]:
        label(c,x,y,v,10,col,"Helvetica-Bold","center")
    label(c,55,4,"wall",9,MUTED,"Helvetica","center")
    label(c,142,4,"interior",9,MUTED,"Helvetica","center")
    c.setStrokeColor(HexColor(RULE))
    c.setLineWidth(.7)
    for x in (291,337,383,429):
        c.line(x,18,x,114)
    for y in (18,50,82,114):
        c.line(291,y,429,y)
    c.setLineWidth(3)
    c.setStrokeColor(HexColor(WARM))
    c.line(291,18,429,18)
    c.setStrokeColor(HexColor(SEA))
    c.line(291,18,291,50)
    c.line(291,50,337,50)
    c.line(337,50,337,82)
    c.line(337,82,383,82)
    c.line(383,82,383,114)
    for x,y,j in ((291,34,0),(314,50,1),(337,66,2),(360,82,3),(383,98,4)):
        c.setFillColor(HexColor(INK))
        c.circle(x,y,6.7,stroke=0,fill=1)
        label(c,x,y-2.8,str(j),8.3,"#FFFFFF","Helvetica-Bold","center")
    for j in range(4):
        label(c,443,15+32*j,"time "+str(j),9,MUTED)
    label(c,360,3,"frozen spatial links",9,WARM,"Helvetica","center")
    c.showPage()
    c.save()


def wires(path):
    c=Canvas(str(path),pagesize=(500,155),invariant=1)
    c.setAuthor("")
    c.setTitle("Path removal and visits at a shared vertex")
    label(c,2,143,"A    SPIN PAIRING",9,MUTED,"Helvetica-Bold")
    label(c,253,143,"B    REMOVE THE OPEN PATH",9,MUTED,"Helvetica-Bold")
    c.setLineCap(1)
    def grid(dx):
        c.setStrokeColor(HexColor("#CBDAD9"))
        c.setLineWidth(.6)
        for j in range(7):
            x=14+dx+34*j
            c.line(x,26,x,128)
        for j in range(4):
            y=26+34*j
            c.line(14+dx,y,218+dx,y)
    def line(off,points,color,width):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        p=c.beginPath()
        for i,(x,y) in enumerate(points):
            (p.lineTo if i else p.moveTo)(off+14+x*34,26+y*34)
        c.drawPath(p,stroke=1,fill=0)
    chain=[(0,1),(1,1),(2,1),(2,2),(1,2),(1,1),(1,0),(2,0),(3,0),(3,1),(4,1),(5,1),(6,1)]
    for dx in (0,250):
        grid(dx)
        if dx:
            c.setFillColor(HexColor("#CDE5E0"))
            for i,j in set(chain):
                c.circle(14+dx+i*34,26+j*34,6 if (i,j)==(1,1) else 4,stroke=0,fill=1)
        else:
            line(0,chain,SEA,2.5)
        line(dx,[(4,1),(4.06,1.12),(4.06,2),(5,2),(5,3),(3,3),(3,2),
                 (3.94,2),(3.94,1.12),(4,1)],WARM,2.1)
        c.setFillColor(HexColor(INK))
        for x in [14,218]:
            c.circle(x+dx,60,3.1,fill=1,stroke=0)
    label(c,15,45,"x",10,INK,"Times-Italic","center")
    label(c,218,45,"y",10,INK,"Times-Italic","center")
    label(c,297,74,"2",10,SEA,"Helvetica-Bold","center")
    label(c,399,44,"1",10,SEA,"Helvetica-Bold","center")
    label(c,116,5,"one open path and a closed component",9,MUTED,"Helvetica","center")
    label(c,366,5,"the marked sites acquire radial factors",9,MUTED,"Helvetica","center")
    c.showPage()
    c.save()


def xy_cuts(path):
    c = Canvas(str(path), pagesize=(500, 149), invariant=1)
    c.setAuthor("")
    c.setTitle("Two cuts and a tube")
    c.setLineJoin(1)
    c.setLineCap(1)
    for dx in (0, 255):
        label(c, dx+5, 136, "A    TWO CUTS" if not dx else "B    A FIXED CROSS SECTION",
              9, MUTED, "Helvetica-Bold")
        c.setLineWidth(.6)
        c.setFillColor(HexColor("#F2F6F7"))
        c.setStrokeColor(HexColor(RULE))
        c.rect(dx+10, 27, 220, 93, stroke=1, fill=1)
        if dx:
            c.setFillColor(HexColor("#C4E2DB"))
            c.rect(dx+10, 54, 220, 39, stroke=0, fill=1)
        for i in range(11):
            x = dx+20+20*i
            c.line(x, 27, x, 120)
        for j in range(7):
            y = 34.5+13*j
            c.line(dx+10, y, dx+230, y)
        c.setLineWidth(1.6)
        if dx:
            c.setStrokeColor(HexColor(SEA))
            for j in (2, 3, 4):
                c.line(dx+10, 34.5+13*j, dx+230, 34.5+13*j)
            for j in range(11):
                c.line(dx+20+20*j, 60.5, dx+20+20*j, 86.5)
        else:
            for x, color in [(70,SEA), (170,WARM)]:
                c.setStrokeColor(HexColor(color))
                c.setLineWidth(2.4)
                for j in range(7):
                    c.line(x-10, 34.5+13*j, x+10, 34.5+13*j)
                c.setLineWidth(.9)
                c.setDash([3, 2])
                c.line(x, 23, x, 124)
                c.setDash([])
        for x in (13, 227):
            c.setStrokeColor(HexColor(INK))
            c.setLineWidth(1.4)
            c.line(dx+x-4, 73.5-3, dx+x, 73.5)
            c.line(dx+x-4, 73.5+3, dx+x, 73.5)
        label(c, dx+120, 7, "two spin pairs cross half the period" if not dx else
              "the tube wraps in one direction only", 9, MUTED, "Helvetica", "center")
    c.showPage()
    c.save()


def xy_streets(path):
    c = Canvas(str(path), pagesize=(500, 158), invariant=1)
    c.setAuthor("")
    c.setTitle("Available bonds around a deleted edge")
    c.setLineCap(1)
    c.setLineJoin(1)

    def line(a, b, color, width=1.8, dash=()):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        c.setDash(list(dash))
        c.line(*a, *b)
        c.setDash([])

    def point(p, name, dx, dy, color=INK):
        c.setFillColor(HexColor(color))
        c.circle(*p, 3.3, stroke=0, fill=1)
        if name:
            label(c, p[0]+dx, p[1]+dy, name, 11, color, "Times-Italic", "center")

    label(c, 5, 145, "A    A TURN INTO THE STEP", 9, MUTED, "Helvetica-Bold")
    label(c, 261, 145, "B    A SECOND WAY AROUND", 9, MUTED, "Helvetica-Bold")
    u, v = (64,77), (163,77)
    left, right = (15,77), (212,77)
    a, b, w, h = (64,118), (163,118), (64,36), (163,36)
    for p,q in [(left,u),(v,right),(b,v),(u,a),(v,h)]:
        line(p,q,SEA)
    line(a,b,WARM,2.6)
    line(u,v,MUTED,1.6,(3,3))
    line(w,u,MUTED,1.6,(3,3))
    for p, name, dx, dy in [(u,"u",-9,-14),(v,"v",10,-14),(left,"",0,0),
                            (right,"",0,0),(w,"w",-11,-4),(h,"",0,0)]:
        point(p,name,dx,dy)
    point(a,"A",-12,0,SEA)
    point(b,"B",11,0)
    label(c,115,6,"a fresh tip ensures the orange bond is free",9,MUTED,"Helvetica","center")
    c0, a0, a1, corner = (319,43),(319,105),(365,68),(365,130)
    v0, b0 = (446,43),(446,105)
    for p,q in [(a0,c0),(a1,c0),(v0,b0),(a0,b0)]:
        line(p,q,SEA)
    line(a0,corner,WARM,2.6)
    line(corner,a1,WARM,2.6)
    line(c0,v0,MUTED,1.6,(3,3))
    point(a0,"A",-12,-3,SEA)
    point(a1,"A'",12,0,SEA)
    point(b0,"B",11,-4)
    point(corner,"",0,0,WARM)
    point(c0,"u",-8,-13)
    point(v0,"v",8,-13)
    label(c,378,6,"two perpendicular fresh tips give two bonds",9,MUTED,"Helvetica","center")
    c.showPage()
    c.save()


def spin_tests(path):
    c = Canvas(str(path), pagesize=(500, 156), invariant=1)
    c.setTitle("Mixed tests in Fourier space")
    c.setAuthor("")
    c.setLineCap(1)
    c.setLineJoin(1)
    label(c, 8,141,"A    TWO SITE SUMS",9,MUTED,"Helvetica-Bold")
    label(c,253,141,"B    TESTING EACH NONZERO MODE",9,MUTED,"Helvetica-Bold")

    def vec(x,y,u,v,scale,col,thick):
        import math
        c.setLineWidth(thick)
        c.setStrokeColor(HexColor(col))
        c.line(x,y,u,v)
        a = math.atan2(v-y,u-x)
        for b in (-.49,.49):
            c.line(u,v,u-scale*math.cos(a+b),v-scale*math.sin(a+b))

    p = (91,77)
    for x,y in ((11,77),(91,21),(174,77),(91,113)):
        c.setLineWidth(.7)
        c.setStrokeColor(HexColor(RULE))
        c.line(*p,x,y)
    for x,y,dx,dy,col in [(11,77,24,4,WARM),(91,21,18,16,WARM),
                          (174,77,-10,23,WARM),(91,113,23,9,WARM),(91,77,16,19,SEA)]:
        c.setFillColor(HexColor(INK))
        c.circle(x,y,2.2,stroke=0,fill=1)
        vec(x,y,x+dx,y+dy,5,col,1.8)
    label(c,90,6,"each neighbor contributes a difference",9,MUTED,"Helvetica","center")
    c.setStrokeColor(HexColor(RULE))
    c.setLineWidth(.65)
    c.line(216,10,216,125)
    for y,t,a,b,col in [(105,"1","constant vector","control the local gradient",SEA),
                         (50,"2","inverse Laplacian","retain the spin variance",WARM)]:
        c.setFillColor(HexColor(col))
        c.circle(260,y,11,stroke=0,fill=1)
        label(c,260,y-3.4,t,10,"#FFFFFF","Helvetica-Bold","center")
        label(c,285,y+2,a,11,INK,"Helvetica-Bold")
        label(c,285,y-13,b,10,MUTED)
    c.showPage()
    c.save()


def spin_charges(path):
    c = Canvas(str(path), pagesize=(500,120), invariant=1)
    c.setTitle("The charge-raising multiplication operator")
    c.setAuthor("")
    c.setLineCap(1)
    c.setLineJoin(1)
    for i,tag in enumerate(("q - 1","q","q + 1")):
        x = 72+178*i
        c.setStrokeColor(HexColor(SEA if i==1 else RULE))
        c.setLineWidth(1.1)
        c.setFillColor(HexColor("#DAEFE8" if i==1 else "#F0F4F6"))
        c.roundRect(x-55,30,110,62,4,fill=1,stroke=1)
        label(c,x,65,tag,14,INK,"Times-Italic","center")
        label(c,x,46,("source sector","both roles","target sector")[i],9,MUTED,"Helvetica","center")
    for x,col in ((135,WARM),(313,SEA)):
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(1.7)
        c.line(x,60,x+52,60)
        c.line(x+46,55,x+52,60)
        c.line(x+46,65,x+52,60)
        label(c,x+26,73,"S",13,col,"Times-Italic","center")
    label(c,160,10,"incoming",9,WARM,"Helvetica-Bold","center")
    label(c,340,10,"outgoing",9,SEA,"Helvetica-Bold","center")
    label(c,250,108,"THE TWO SQUARED NORMS AT q AGREE",9,MUTED,"Helvetica-Bold","center")
    c.showPage()
    c.save()


def rounded_paths(path):
    c = Canvas(str(path), pagesize=(500, 187), invariant=1)
    c.setTitle("Two lifts on the nested grids of period 13")
    c.setAuthor("")
    c.setLineCap(1)
    c.setLineJoin(1)
    label(c,5,174,"NEIGHBORING STARTS AT PERIOD 13",9,MUTED,"Helvetica-Bold")
    label(c,491,174,"one possible pair of paths",9,MUTED,"Helvetica","right")

    def point(j,x):
        return 64+32*x, 143-31*j

    for j in range(5):
        l = 2**(4-j)
        a,b = point(j,0),point(j,13)
        label(c, 6,a[1]-3,"level "+str(j),9,MUTED)
        c.setStrokeColor(HexColor(RULE))
        c.setLineWidth(.7)
        c.line(*a,*b)
        for u in range(l+1):
            p = point(j,(u*13)//l)
            c.setFillColor(HexColor(MUTED))
            c.circle(*p,2.1,stroke=0,fill=1)
    for x in range(14):
        a,b=point(0,x)
        label(c,a,b+8,str(x),8,MUTED,"Helvetica","center")
    for points,col in [([(0,5),(1,4),(2,6)],WARM),
                       ([(0,6),(1,6),(2,6),(3,6),(4,0)],SEA)]:
        c.setLineWidth(2)
        c.setStrokeColor(HexColor(col))
        c.setFillColor(HexColor(col))
        pts = [point(*k) for k in points]
        for p,q in zip(pts,pts[1:]):
            c.line(*p,*q)
        for p in pts:
            c.circle(*p,3.6,stroke=0,fill=1)
    label(c,274,89,"same lift from here on",9,SEA,"Helvetica-Bold")
    label(c,65,3,"0",9,SEA,"Helvetica","center")
    label(c,480,3,"13",9,MUTED,"Helvetica","center")
    label(c,320,3,"the two end labels agree on the torus",9,MUTED,"Helvetica","center")
    c.showPage()
    c.save()


def winding_lines(path):
    c = Canvas(str(path), pagesize=(500, 132), invariant=1)
    c.setTitle("A covariant field compares two loops")
    c.setAuthor("")
    c.setLineJoin(1)
    c.setLineCap(1)
    label(c,5,120,"ONE CIRCUIT AT TWO CONSECUTIVE TIMES",9,MUTED,"Helvetica-Bold")
    for i in range(9):
        x=48+49*i
        c.setLineWidth(1)
        c.setStrokeColor(HexColor(RULE))
        c.line(x,34,x,95)
    for y,col,name in [(34,SEA,"U"),(95,WARM,"V")]:
        c.setLineWidth(1.9)
        c.setStrokeColor(HexColor(col))
        c.setFillColor(HexColor(col))
        label(c,23,y-4,name,12,col,"Times-Italic","center")
        c.line(48,y,440,y)
        for i in range(9):
            x=48+49*i
            c.circle(x,y,2.9,stroke=0,fill=1)
            if i<8:
                c.line(x+21,y+3,x+26,y)
                c.line(x+21,y-3,x+26,y)
    for x in (48,440):
        c.setStrokeColor(HexColor(INK))
        c.setLineWidth(2)
        c.line(x,41,x,88)
    for x in (39,451):
        label(c,x,62,"v",11,INK,"Times-Italic","center")
    label(c,244,6,"both vertical ends represent the same spatial site",9,MUTED,"Helvetica","center")
    c.showPage()
    c.save()


def boost_bands(path):
    """A massive orbit and the corresponding positive sign interval."""
    from math import exp, sqrt
    c = Canvas(str(path), pagesize=(500,150), invariant=1)
    c.setAuthor("")
    c.setTitle("Open energy intervals and independent subspaces")
    for x,name in [(4,"A    ENERGY ON A MASS SHELL"),(266,"B    TEST MULTIPLIER")]:
        label(c,x,137,name,9,MUTED,"Helvetica-Bold")
    c.setLineJoin(1)
    c.setLineCap(1)

    def line(a,b,col,width=0.75,dash=()):
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(width)
        c.setDash(list(dash))
        c.line(*a,*b)

    def plot(fn,aa,bb,style):
        p=c.beginPath()
        p.moveTo(*fn(aa))
        for j in range(1,181):
            p.lineTo(*fn(aa+(bb-aa)*j/180))
        c.setLineWidth(1.9)
        c.setDash([])
        c.setStrokeColor(HexColor(style))
        c.drawPath(p)

    def orbit(r):
        return 30+132*r,18+86*sqrt(.30**2+r*r)

    def pulse(s):
        v=exp(-1.6*s)
        return 278+147*s,55+385*(1-v)*(v-exp(-1.6))

    for j in range(5):
        a,b=[.46,.59,.69,.765,.823,.86][j:j+2]
        c.setFillColor(HexColor(["#D2E9E5","#E6F3F0"][j%2]))
        c.rect(30,18+86*a,173,86*(b-a),stroke=0,fill=1)
        c.rect(pulse(a)[0],55,pulse(b)[0]-pulse(a)[0],69,stroke=0,fill=1)
    line((30,18),(30,126),MUTED)
    line((30,18),(224,18),MUTED)
    line((30,104),(221,104),MUTED,.7,(3,3))
    label(c,20,101,"d",11,INK,"Times-Italic","right")
    label(c,20,42,"m",11,SEA,"Times-Italic","right")
    label(c,20,122,"E",11,INK,"Times-Italic","right")
    label(c,222,4,"momentum",9,MUTED,"Helvetica","right")
    plot(orbit,0,sqrt(1-.3**2),SEA)
    plot(orbit,sqrt(1-.3**2),1.18,WARM)
    c.setFillColor(HexColor(SEA))
    c.circle(*orbit(0),2.4,stroke=0,fill=1)
    line((278,17),(278,126),MUTED)
    line((278,55),(487,55),MUTED)
    line((425,22),(425,120),MUTED,.7,(3,3))
    label(c,278,40,"0",9,MUTED,"Helvetica","center")
    label(c,430,69,"d",11,INK,"Times-Italic")
    label(c,487,61,"E",11,INK,"Times-Italic","right")
    plot(pulse,0,1,SEA)
    plot(pulse,1,1.37,WARM)
    label(c,382,4,"shading marks the same subintervals",8.7,MUTED,"Helvetica","center")
    c.showPage()
    c.save()


def cubic_modes(path):
    from math import pi, sin
    c = Canvas(str(path), pagesize=(500, 160), invariant=1)
    c.setTitle("Alternating signs at the Fourier corner")
    c.setAuthor("")
    c.setLineCap(1)
    c.setLineJoin(1)
    label(c,6,148,"A    CORNER MODE IN A PLANE",9,MUTED,"Helvetica-Bold")
    label(c,238,148,"B    SINE WEIGHT NEAR THE FACES",9,MUTED,"Helvetica-Bold")
    c.setLineWidth(.45)
    c.setStrokeColor(HexColor(RULE))
    for i in range(7):
        c.line(44,26+17*i,180,26+17*i)
    for i in range(9):
        c.line(44+17*i,26,44+17*i,128)
    for i in range(9):
        for j in range(7):
            x,y=44+17*i,26+17*j
            plus=(i+j)%2==0
            c.setFillColor(HexColor(SEA if plus else WARM))
            c.circle(x,y,5.2,stroke=0,fill=1)
            c.setStrokeColor(HexColor("#FFFFFF"))
            c.setLineWidth(1.1)
            c.line(x-2.4,y,x+2.4,y)
            if plus:
                c.line(x,y-2.4,x,y+2.4)
    label(c,112,5,"the next plane reverses all signs",9,MUTED,anchor="center")
    def X(d):
        return 244+18.5*d

    c.setStrokeColor(HexColor(RULE))
    c.setLineWidth(.75)
    c.line(X(0),77,X(13),77)
    for i in [0,13]:
        c.line(X(i),23,X(i),131)
    for sign in (-1,1):
        p=c.beginPath()
        p.moveTo(X(0),77)
        for i in range(1,151):
            p.lineTo(X(13*i/150),77+sign*53*sin(pi*i/150))
        c.setDash([2,2])
        c.drawPath(p)
    c.setDash([])
    for i in range(1,13):
        y=77+(-1)**i*53*sin(pi*i/13)
        col=HexColor(SEA if i%2==0 else WARM)
        c.setStrokeColor(col)
        c.setFillColor(col)
        c.setLineWidth(1.75)
        c.line(X(i),77,X(i),y)
        c.circle(X(i),y,3.5,stroke=0,fill=1)
    label(c,364,5,"zero at both exterior sites",9,MUTED,anchor="center")
    c.showPage()
    c.save()


def corner_curve(path):
    from math import pi, sqrt, exp, fsum
    from collections import Counter
    from itertools import product
    shells=Counter(i*i+j*j+k*k for i,j,k in product(range(1,18,2),repeat=3))

    def p(a):
        def term(m,n,s,b):
            z=s*pi*sqrt(m)/a
            return b*n*(10/s)**5*exp(-z)*(z*z+3*z+3)

        return (pi**2*1000/(24*a**3))*fsum(term(m,n,s,b)
           for m,n in shells.items() for s,b in ((10,-2),(11,10),(12,-8)))

    c = Canvas(str(path),pagesize=(500,193),invariant=1)
    c.setTitle("Sign change in the limiting corner value")
    c.setAuthor("")
    label(c,4,182,"CORNER VALUE",9,MUTED,"Helvetica-Bold")
    label(c,493,182,"SHORT-DISTANCE LIMIT",9,MUTED,"Helvetica-Bold","right")
    def X(a):
        return 51+218*(a-4)

    def Y(b):
        return 30+(b+.001)*19300

    root=5.100855406611406
    c.setLineWidth(.55)
    for j in (-1,0,1,2,3,4,5,6):
        y=Y(.001*j)
        c.setStrokeColor(HexColor(MUTED if j==0 else "#DAE4E7"))
        c.line(51,y,487,y)
        label(c,43,y-3,("%.3f"%(j/1000)) if j else "0",8.2,MUTED,anchor="right")
    for a in [4,4.5,5,5.5,6]:
        label(c,X(a),17,"%g"%a,8.5,MUTED,anchor="center")
    label(c,268,2,"grid spacing divided by time step",9,MUTED,anchor="center")
    c.setStrokeColor(HexColor(MUTED))
    c.setDash([2,2])
    c.line(X(root),Y(0),X(root),Y(.0056))
    c.setDash([])
    label(c,X(root)-7,Y(.0053),"5.1008554...",10,INK,"Helvetica-Bold","right")
    for a,b,col in [(4,root,WARM),(root,6,SEA)]:
        line=c.beginPath()
        line.moveTo(X(a),Y(p(a)))
        for i in range(1,145):
            u=a+(b-a)*i/144
            line.lineTo(X(u),Y(p(u)))
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(2.1)
        c.drawPath(line)
    c.setFillColor(HexColor(INK))
    c.circle(X(root),Y(0),3.4,stroke=0,fill=1)
    c.showPage()
    c.save()


def rank_curves(path):
    from math import sqrt, asinh
    c = Canvas(str(path), pagesize=(500,184),invariant=1)
    c.setAuthor("")
    c.setTitle("Limiting rank fractions and logarithms of determinants")
    c.setLineJoin(1)
    c.setLineCap(1)
    for axis, title in enumerate(["A    FRACTION ABOVE THRESHOLD", "B    LOG DETERMINANT"]):
        x0=34+252*axis
        label(c,x0-28,171,title,9,MUTED,"Helvetica-Bold")
        X=lambda p: x0+132*p
        Y=lambda v: 31+118*v
        for level in (0,.25,.5,.75,1):
            y=Y(level)
            c.setLineWidth(.55)
            c.setStrokeColor(HexColor("#D0DEE3" if level else MUTED))
            c.line(X(0),y,X(1.5),y)
            label(c,x0-7,y-3,"%g"%level,8,MUTED,anchor="right")
        for p in (0,.5,1,1.5):
            label(c,X(p),19,"%g"%p,8.5,MUTED,anchor="center")
        c.setDash([2,3])
        c.setStrokeColor(HexColor(RULE))
        c.line(X(1),Y(0),X(1),Y(1))
        c.setDash([])
        for a,col in [(0,SEA),(.65,WARM),(1.1,INK)]:
            b=c.beginPath()
            b.moveTo(X(0),Y(0))
            b.lineTo(X(a),Y(0))
            for j in range(1,211):
                p=a+(1.5-a)*(j/210)**2
                r=min(1.,sqrt(max(0.,p*p-a*a)))
                f=p*r-(r*sqrt(a*a+r*r)+(a*a*asinh(r/a) if a else 0))/2
                b.lineTo(X(p),Y(f if axis else r))
            c.setStrokeColor(HexColor(col))
            c.setLineWidth(1.7)
            c.drawPath(b)
    for x,u,col in [(7,"0",SEA),(92,"0.65",WARM),(192,"1.1",INK)]:
        c.setStrokeColor(HexColor(col))
        c.line(x,6,x+14,6)
        label(c,x+20,3,"Lm = "+u,8.5,col)
    label(c,490,3,"horizontal axis     p",8.5,MUTED,anchor="right")
    c.showPage()
    c.save()


def delayed_rank(path):
    from math import log
    c = Canvas(str(path), pagesize=(500,151),invariant=1)
    c.setAuthor("")
    c.setTitle("The central contribution in the massless free example")
    c.setLineJoin(1)
    c.setLineCap(1)
    label(c,5,140,"SCALED CENTRAL VALUE",9,MUTED,"Helvetica-Bold")
    label(c,493,140,"FREE MASSLESS SCALAR",9,MUTED,"Helvetica-Bold","right")
    X=lambda k: 34+149*(k-9)
    Y=lambda u: 27+41*u
    def scaled(k):
        n=10**k
        t=1+log(n)
        return n/6*(t**-7-(t+1)**-7)

    for v in [0,1,2]:
        c.setLineWidth(.65)
        c.setStrokeColor(HexColor(RULE if v!=1 else MUTED))
        c.line(X(9),Y(v),X(12),Y(v))
        label(c,26,Y(v)-3,str(v),8.5,MUTED,anchor="right")
    for k in (9,10,11,12):
        label(c,X(k),14,"10^"+str(k),8.5,MUTED,anchor="center")
    u0=log(322549705891)/log(10)
    for lo,hi,col in [(9,u0,WARM),(u0,12,SEA)]:
        path0=c.beginPath()
        path0.moveTo(X(lo),Y(scaled(lo)))
        for i in range(1,121):
            u=lo+(hi-lo)*i/120
            path0.lineTo(X(u),Y(scaled(u)))
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(1.9)
        c.drawPath(path0)
    c.setFillColor(HexColor(INK))
    c.circle(X(u0),Y(1),3.1,fill=1,stroke=0)
    c.setLineWidth(.75)
    c.setStrokeColor(HexColor(INK))
    c.line(X(u0)-4,Y(1)+3,X(u0)-38,Y(1)+31)
    label(c,X(u0)-42,Y(1)+29,"first detection at n = 322,549,705,891",9.2,INK,"Helvetica-Bold","right")
    label(c,255,1,"number of sites, logarithmic scale",8.4,MUTED,anchor="center")
    c.showPage()
    c.save()


def local_shift(path):
    c = Canvas(str(path), pagesize=(500,173), invariant=1)
    c.setTitle("A square loop and the longitudinal change of variables")
    c.setAuthor("")
    c.setLineCap(1)
    c.setLineJoin(1)
    label(c,4,160,"A    PROJECTION ON THE XY PLANE",9,MUTED,"Helvetica-Bold")
    label(c,256,160,"B    CUTOFF IN TWO TRANSVERSE AXES",9,MUTED,"Helvetica-Bold")
    X=lambda x: 46+36*x
    Y=lambda y: 38+26*y
    def rect(x0,y0,x1,y1,col):
        c.setFillColor(HexColor(col))
        c.rect(x0,y0,x1-x0,y1-y0,fill=1,stroke=0)

    rect(X(0),Y(0),X(1),Y(1),"#C9E4DE")
    rect(X(1),Y(-1),X(2),Y(2),"#F8E0CB")
    c.setLineWidth(.5)
    c.setStrokeColor(HexColor(RULE))
    for i in range(5):
        c.line(X(i),Y(-1),X(i),Y(4))
    for j in range(-1,5):
        c.line(X(0),Y(j),X(4),Y(j))
    c.setLineWidth(1.8)
    c.setStrokeColor(HexColor(SEA))
    c.rect(X(.44),Y(.45),108,78,stroke=1,fill=0)
    c.setFillColor(HexColor(SEA))
    c.circle(X(.44),Y(.45),3,stroke=0,fill=1)
    c.line(X(2.6),Y(.45),X(2.44),Y(.45)+3)
    c.line(X(2.6),Y(.45),X(2.44),Y(.45)-3)
    c.setStrokeColor(HexColor(WARM))
    c.setLineWidth(3.3)
    c.line(X(1),Y(.45),X(2),Y(.45))
    c.setStrokeColor(HexColor(INK))
    c.setLineWidth(1.4)
    c.setDash([2,2])
    c.line(X(0),Y(-1),X(2),Y(-1))
    c.setDash([])
    label(c,X(.10),Y(.68),"D",9,SEA,"Helvetica-Bold")
    label(c,196,Y(2.5),"3r",10,SEA,"Times-Italic")
    label(c,X(1.5),Y(1.31),"strip",8.8,WARM,"Helvetica-Bold","center")
    label(c,X(1),1,"auxiliary line",8,MUTED,anchor="center")
    label(c,36,Y(0)-3,"0",8,MUTED,anchor="right")
    label(c,36,Y(4)-3,"4r",8,MUTED,anchor="right")
    label(c,36,Y(-1)-3,"-r",8,MUTED,anchor="right")
    for j,col in enumerate(("#FBEFE4","#F9E7D7","#F6D8BF","#F2C7A4","#ECB787","#E7A364")):
        d=22*(6-j)/6
        rect(344-d,65-d,402+d,92+d,col)
    rect(344,65,402,92,"#F9EBD9")
    label(c,373,75,"cutoff 1",9,WARM,"Helvetica-Bold","center")
    label(c,373,27,"cutoff decreases to zero",9,MUTED,anchor="center")
    label(c,373,13,"over a distance r",9,MUTED,anchor="center")
    c.setStrokeColor(HexColor(MUTED))
    c.setLineWidth(.8)
    c.line(313,43,313,114)
    c.line(322,123,424,123)
    label(c,373,130,"y",10,INK,"Times-Italic","center")
    label(c,300,74,"z",10,INK,"Times-Italic","center")
    c.showPage()
    c.save()


def coupled_axes(path):
    c=Canvas(str(path),pagesize=(500,166),invariant=1)
    c.setAuthor("")
    c.setTitle("Neighboring paths use the same rounding variable")
    c.setLineCap(1)
    c.setLineJoin(1)
    label(c,5,154,"ONE TRANSVERSE COORDINATE",9,MUTED,"Helvetica-Bold")
    label(c,492,154,"shared uniforms",9,MUTED,"Helvetica","right")
    X=lambda x:78+20*x
    Y=lambda j:130-28*j
    for j in range(5):
        col=HexColor(RULE)
        label(c,4,Y(j)-3,("sites" if j==0 else "step "+str(2**j)),9,MUTED)
        c.setStrokeColor(col)
        c.setLineWidth(.45)
        c.line(X(0),Y(j),X(16),Y(j))
        c.setFillColor(col)
        for i in range(0,17,2**j):
            c.circle(X(i),Y(j),1.7,stroke=0,fill=1)
    for seq,col in [([5,4,4,8],SEA),([6,6,8,8],WARM)]:
        c.setLineWidth(1.65)
        c.setStrokeColor(HexColor(col))
        c.setFillColor(HexColor(col))
        for j in range(3):
            c.line(X(seq[j]),Y(j),X(seq[j+1]),Y(j+1))
            c.circle(X(seq[j]),Y(j),3.0,stroke=0,fill=1)
    c.setFillColor(HexColor(INK))
    c.setStrokeColor(HexColor(INK))
    c.line(X(8),Y(3),X(16),Y(4))
    c.circle(X(8),Y(3),3.4,stroke=0,fill=1)
    c.circle(X(16),Y(4),3.4,stroke=0,fill=1)
    for i,j,v in [(5,0,"5"),(6,0,"6"),(4,1,"4"),(6,1,"6"),(4,2,"4"),(8,2,"8"),(8,3,"8"),(16,4,"16")]:
        label(c,X(i)-9 if i in (4,5) else X(i)+10,Y(j)+5,v,8,INK,anchor="center")
    for j,t in enumerate(["0.72","0.26","0.40","0.32"],1):
        label(c,479,Y(j)+10,t,9,MUTED,anchor="right")
    label(c,4,2,"A point rounds up if the draw is below the linear interpolation probability.",8.6,MUTED)
    c.showPage()
    c.save()


def periodic_coefficient(path):
    """Rounded points from tests/periodic_coefficient.py with a linear x axis."""
    c=Canvas(str(path),pagesize=(500,158),invariant=1)
    c.setAuthor("")
    c.setTitle("Sign of the first correction at fixed spatial period")
    values=[.00127292,-.06062603,-.10234637,-.12323013,-.13341489,
            -.13877340,-.14189381,-.14388093,-.14523529,-.14620554,
            -.14692709,-.14747949,-.14791240,-.14825830,-.14853923]
    X=lambda i:47+(i-2)*29
    Y=lambda y:132+680*y
    label(c,2,146,"COEFFICIENT",8,MUTED,"Helvetica-Bold")
    label(c,495,146,"SPATIAL PERIOD",8,MUTED,"Helvetica-Bold","right")
    for u in [0,-.05,-.1,-.15]:
        c.setStrokeColor(HexColor(RULE))
        c.setLineWidth(.5)
        c.line(X(2)-5,Y(u),X(16)+6,Y(u))
        label(c,34,Y(u)-3,f"{u:.2f}",9,MUTED,anchor="right")
    c.setLineWidth(.85)
    c.setStrokeColor(HexColor(WARM))
    c.setDash(4,2)
    c.line(X(2)-5,Y(-.1505233063),X(16)+6,Y(-.1505233063))
    c.setDash()
    label(c,462,26,"limit",9,WARM)
    for i,b in enumerate(values,2):
        c.setFillColor(HexColor(SEA if i!=2 else WARM))
        c.circle(X(i),Y(b),2.9,stroke=0,fill=1)
        label(c,X(i),7,str(i),9,INK,anchor="center")
    label(c,62,118,"+0.001273",9,WARM,"Helvetica-Bold")
    label(c,88,94,"-0.060626",9,SEA)
    label(c,409,40,"-0.148539",9,SEA)
    c.showPage()
    c.save()


def electric_actions(path):
    """Midpoints rounded to eight decimals from tests/electric_action.py."""
    c=Canvas(str(path),pagesize=(500,166),invariant=1)
    c.setTitle("Coefficient of inverse bare coupling for SU(2)")
    c.setAuthor("")
    data=(13.75081533,13.29402814,12.91569038,12.71811254,12.62143524,
          12.57107169,12.54208703,12.52380326,12.51142527,12.50259921,12.49605757)
    X=lambda i:43+39*(i-2)
    Y=lambda z:26+78*(z-12.46372455)
    label(c,2,151,"ELECTRIC ACTION",9,MUTED,"Helvetica-Bold")
    label(c,494,151,"SPATIAL PERIOD",8,MUTED,"Helvetica-Bold","right")
    for z in (12.8,13.2,13.6):
        c.setLineWidth(.4)
        c.setStrokeColor(HexColor(RULE))
        c.line(39,Y(z),486,Y(z))
        label(c,34,Y(z)-3,str(z),9,MUTED,anchor="right")
    c.setStrokeColor(HexColor(WARM))
    c.setLineWidth(.8)
    c.setDash(3.4,2)
    c.line(39,26,445,26)
    c.setDash()
    label(c,448,23,"12.46372",9,WARM)
    for i,b in enumerate(data,2):
        c.setFillColor(HexColor(SEA))
        c.circle(X(i),Y(b),3,fill=1,stroke=0)
        label(c,X(i),6,str(i),9,INK,anchor="center")
    for i in [2,4,6,12]:
        label(c,X(i)+6,Y(data[i-2])+5,f"{data[i-2]:.5f}",9,SEA)
    c.showPage()
    c.save()


def spread_line(path):
    c=Canvas(str(path),pagesize=(500,179),invariant=1)
    c.setTitle("A spread line with the same endpoints")
    c.setAuthor("")
    c.setLineWidth(.45)
    c.setLineJoin(1)
    c.setLineCap(1)
    for x in [27,349]:
        for side,fill in [(116,"#EFF6F5"),(58,"#D9EDE9"),(29,"#BBE1D9")]:
            c.setFillColor(HexColor(fill))
            c.setStrokeColor(HexColor(RULE))
            c.rect(x,26,side,side,stroke=1,fill=1)
        for i in range(9):
            c.setStrokeColor(HexColor(RULE))
            c.setLineWidth(.25)
            c.line(x+14.5*i,26,x+14.5*i,142)
            c.line(x,26+14.5*i,x+116,26+14.5*i)
    c.setLineWidth(1.25)
    c.setStrokeColor(HexColor(MUTED))
    c.setDash(4,3)
    c.line(27,26,349,26)
    c.setDash()
    path_points=[(0,0),(1,0),(1,1),(3,1),(3,2),(5,2),(5,6)]
    for x in [27,349]:
        c.setLineWidth(2.1)
        c.setStrokeColor(HexColor(SEA))
        c.setFillColor(HexColor(SEA))
        for (i,j),(k,l) in zip(path_points,path_points[1:]):
            c.line(x+14.5*i,26+14.5*j,x+14.5*k,26+14.5*l)
        for i,j in path_points[::2]:
            c.circle(x+14.5*i,26+14.5*j,3.15,stroke=0,fill=1)
    a,b=27+14.5*5,349+14.5*5
    c.line(a,113,b,113)
    c.setStrokeColor(HexColor(WARM))
    c.setLineWidth(.75)
    c.line(245,29,245,109)
    for t in [29,109]:
        c.line(241,t,249,t)
    label(c,253,66,"offset",9,WARM)
    label(c,245,122,"displaced transport",10,SEA,"Helvetica-Bold","center")
    label(c,203,12,"original line",9,MUTED,anchor="center")
    label(c,26,10,"start",9,INK,anchor="center")
    label(c,350,10,"end",9,INK,anchor="center")
    label(c,26,155,"outward walk",9,SEA,"Helvetica-Bold")
    label(c,349,155,"translated reverse",9,SEA,"Helvetica-Bold")
    c.showPage()
    c.save()


def corner_paths(path):
    c=Canvas(str(path),pagesize=(500,166),invariant=1)
    c.setTitle("Two randomized paths at width eight")
    c.setAuthor("")
    c.setLineWidth(.4)
    c.setLineJoin(1)
    c.setLineCap(1)
    for i in range(43):
        c.setStrokeColor(HexColor(RULE))
        c.line(20+i*11,33,20+i*11,121)
    for j in range(9):
        c.line(20,33+11*j,482,33+11*j)
    c.setLineWidth(1.2)
    c.setStrokeColor(HexColor(MUTED))
    c.setDash(4,3)
    c.line(20,33,328,33)
    c.setDash()
    for b,turns,ink in [(7,[1,2,5,9],SEA),(4,[1,3,7,13],WARM)]:
        c.setStrokeColor(HexColor(ink))
        c.setFillColor(HexColor(ink))
        c.setLineWidth(1.8)
        for x in [20,328]:
            a,d=x,33
            for v,t in zip([1,2,4,8],turns):
                e,f=x+11*t,33+11*(v*b//8)
                c.line(a,d,e,d)
                c.line(e,d,e,f)
                c.circle(e,f,2.45,fill=1,stroke=0)
                a,d=e,f
        c.line(a-308,d,a,d)
    label(c,20,142,"outward",10,INK,"Helvetica-Bold")
    label(c,480,142,"translated reverse",10,INK,"Helvetica-Bold","right")
    label(c,260,128,"offset 7",9,SEA,"Helvetica-Bold","center")
    c.setFillColor(HexColor("#FFFFFF"))
    c.rect(267,59,46,12,stroke=0,fill=1)
    label(c,290,62,"offset 4",9,WARM,"Helvetica-Bold","center")
    label(c,20,12,"start",9,INK,anchor="center")
    label(c,328,12,"end",9,INK,anchor="center")
    label(c,177,12,"original length 28",9,MUTED,anchor="center")
    c.showPage()
    c.save()


def source_paths(path):
    c=Canvas(str(path),pagesize=(500,192),invariant=1)
    c.setTitle("Early currents and the shared displacement")
    c.setAuthor("")
    c.setLineWidth(.5)
    c.setLineJoin(1)
    c.setLineCap(1)
    for x in [88,412]:
        for radius,fill in [(69,"#F3F8F8"),(43,"#E6F1F1"),(22,"#C8E5E0")]:
            c.setFillColor(HexColor(fill))
            c.setStrokeColor(HexColor(RULE))
            c.rect(x-radius,93-radius,2*radius,2*radius,stroke=1,fill=1)
    c.setStrokeColor(HexColor(MUTED))
    c.setLineWidth(.95)
    c.setDash(4,3)
    c.line(88,93,412,93)
    c.setDash()
    def route(points,ink):
        c.setFillColor(HexColor(ink))
        c.setStrokeColor(HexColor(ink))
        c.setLineWidth(2)
        for (x,y),(u,v) in zip(points, points[1:]):
            c.line(x,y,u,v)
        for x,y in [points[0],points[-1]]:
            c.circle(x,y,2.8,stroke=0,fill=1)
    route([(88,93),(92,93),(92,98),(99,98),(99,106),(107,106),(107,109)],SEA)
    route([(412,93),(408,93),(408,96),(401,96),(401,101),(392,101)],SEA)
    route([(107,109),(123,109),(123,122),(69,122),(69,147)],WARM)
    route([(392,101),(428,101),(428,113),(393,113),(393,147)],WARM)
    route([(69,147),(393,147)],INK)
    label(c,249,157,"common offset",10,INK,"Helvetica-Bold","center")
    label(c,250,80,"straight line",9,MUTED,anchor="center")
    label(c,250,54,"early walk",9,SEA,"Helvetica-Bold","center")
    label(c,250,35,"late connectors",9,WARM,"Helvetica-Bold","center")
    label(c,88,9,"first source",9,INK,anchor="center")
    label(c,412,9,"second source",9,INK,anchor="center")
    c.showPage()
    c.save()


def midpoint_force(path):
    # R_1 at s=1,...,15 from tests/coulomb_axis.py, rounded to eight decimals.
    points=[0.49667664,1.28205889,1.43343237,1.32968078,1.21564221,
            1.14090283,1.09694212,1.07074489,1.05421376,1.04309797,
            1.03520841,1.02936887,1.02490562,1.02140749,1.01860963]
    c=Canvas(str(path),pagesize=(500,226),invariant=1)
    c.setTitle("First correction to the midpoint force")
    c.setAuthor("")
    c.setLineJoin(1)
    c.setLineCap(1)
    x=lambda i: 46+(i-1)*29
    y=lambda v: 36+131*(v-.4)
    label(c,16,208,"First residual",11,INK,"Helvetica-Bold")
    label(c,480,208,"Infinite cubic lattice",9,MUTED,anchor="right")
    for v in [.5,.75,1,1.25,1.5]:
        if v==1:
            c.setDash(4,3)
        c.setLineWidth(.9 if v==1 else .45)
        c.setStrokeColor(HexColor(MUTED if v==1 else RULE))
        c.line(40,y(v),464,y(v))
        c.setDash()
        label(c,32,y(v)-3,f"{v:.2f}",8,MUTED,anchor="right")
    for i in range(1,16):
        label(c,x(i),23,str(i),8,MUTED,anchor="center")
    label(c,248,5,"separation in lattice units",9,INK,anchor="center")
    c.setLineWidth(1.55)
    c.setStrokeColor(HexColor(SEA))
    for i,(a,b) in enumerate(zip(points, points[1:]),1):
        c.line(x(i),y(a),x(i+1),y(b))
    for i,v in enumerate(points,1):
        c.setFillColor(HexColor(WARM if i==3 else SEA))
        c.circle(x(i),y(v),3.4 if i==3 else 2.4,fill=1,stroke=0)
    label(c,x(3)+4,y(points[2])+13,"1.43343",9,WARM,"Helvetica-Bold")
    label(c,x(1)+8,y(points[0])+5,"0.49668",9,SEA,"Helvetica-Bold")
    label(c,461,y(1)-13,"limit 1",9,MUTED,anchor="right")
    c.showPage()
    c.save()


def column_window(path):
    # Individual initialization groups from columns.py and column_cooling.py.
    from math import exp
    groups=[[[0.6034354,0.000139],[0.6040534,0.0001844],[0.599454,0.0037642]],
            [[0.6036485,0.0002139],[0.6037858,0.0001679],[0.6035639,0.0001076]],
            [[0.6051642,0.0001199],[0.6051389,0.0001736],[0.5995359,0.0026248]],
            [[0.6048558,0.0001591],[0.6053704,0.0001039],[0.6049938,0.000122]]]
    c=Canvas(str(path),pagesize=(500,224),invariant=1)
    c.setTitle("First and later observation windows at two inverse couplings")
    c.setAuthor("")
    c.setLineWidth(.6)
    c.setLineJoin(1)
    c.setLineCap(1)
    y=lambda v: 40+10500*(v-.594)
    label(c,13,208,"Single trace",10,INK,"Helvetica-Bold")
    for i,(col,title) in enumerate([(SEA,"Identity"),(INK,"Commuting"),(WARM,"Haar")]):
        c.setFillColor(HexColor(col))
        c.circle(214+96*i,211,2.7,stroke=0,fill=1)
        label(c,222+96*i,208,title,9,col,"Helvetica-Bold")
    for v in [.594,.597,.600,.603,.606]:
        c.setStrokeColor(HexColor(RULE))
        c.line(51,y(v),469,y(v))
        label(c,44,y(v)-3,f"{v:.3f}",9,MUTED,anchor="right")
    c.setStrokeColor(HexColor(MUTED))
    c.setDash(3,3)
    c.setLineWidth(1.1)
    c.line(51,y(exp(-.5)),469,y(exp(-.5)))
    c.setDash()
    label(c,469,y(exp(-.5))+6,"diffusion limit",9,MUTED,anchor="right")
    for g,group in enumerate(groups):
        mid=102+101*g
        label(c,mid,25,"First" if g%2==0 else "Later",9,INK,anchor="center")
        for i,(v,e) in enumerate(group):
            x=mid+18*(i-1)
            col=[SEA,INK,WARM][i]
            c.setStrokeColor(HexColor(col))
            c.setFillColor(HexColor(col))
            c.setLineWidth(1.2)
            c.line(x,y(v-e),x,y(v+e))
            for h in [-e,e]:
                c.line(x-3.3,y(v+h),x+3.3,y(v+h))
            c.circle(x,y(v),2.7,stroke=0,fill=1)
    label(c,152,7,"beta = 128",10,INK,"Helvetica-Bold","center")
    label(c,355,7,"beta = 256",10,INK,"Helvetica-Bold","center")
    c.showPage()
    c.save()


def three_walks(path):
    c=Canvas(str(path),pagesize=(500,205),invariant=1)
    c.setTitle("Matching three spatial transports at a common random site")
    c.setAuthor("")
    c.setLineWidth(.5)
    c.setLineJoin(1)
    c.setLineCap(1)
    for a,b in [(67,70),(257,113),(394,40)]:
        for r,fill in [(34,"#EFF6F5"),(16,"#D9EDE9")]:
            c.setFillColor(HexColor(fill))
            c.setStrokeColor(HexColor(RULE))
            c.rect(a-r,b-r,r*2,r*2,stroke=1,fill=1)
    def draw(points,col,lw=1.6):
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(lw)
        for (a,b),(e,f) in zip(points,points[1:]):
            c.line(a,b,e,f)
    def node(a,b,col,r):
        c.setFillColor(HexColor(col))
        c.circle(a,b,r,stroke=0,fill=1)
    # Root is at (67,70), common displacement (49,46).
    c.setDash(4,2)
    draw([(67,70),(67,113),(257,113)],MUTED,.95)
    draw([(67,70),(394,70),(394,40)],MUTED,.95)
    c.setDash()
    draw([(67,70),(72,70),(72,64),(80,64),(80,91),(116,91),(116,116)],SEA)
    draw([(257,113),(254,113),(254,105),(248,105),(248,136),(306,136),(306,159)],SEA)
    draw([(394,40),(397,40),(397,46),(405,46),(405,25),(443,25),(443,86)],SEA)
    draw([(306,159),(116,159),(116,116)],WARM,2.)
    draw([(443,86),(443,116),(116,116)],WARM,2.)
    for x,y in [(67,70),(257,113),(394,40)]:
        node(x,y,INK,3.6)
    for x,y in [(306,159),(443,86)]:
        node(x,y,WARM,3.3)
    node(116,116,INK,4.6)
    label(c,62,54,"root",9,INK,"Helvetica-Bold","right")
    label(c,261,100,"site 1",9,INK)
    label(c,385,33,"site 2",9,INK,anchor="right")
    label(c,108,129,"meeting site",9,INK,"Helvetica-Bold","right")
    label(c,208,175,"translated return",10,WARM,"Helvetica-Bold","center")
    label(c,196,33,"sampled walks",10,SEA,"Helvetica-Bold","center")
    label(c,196,16,"original connectors in grey",9,MUTED,anchor="center")
    c.showPage()
    c.save()


def grid_tubes(path):
    c=Canvas(str(path),pagesize=(500,172),invariant=1)
    c.setTitle("Separated interior integrations on a rectangular grid")
    c.setAuthor("")
    c.setLineWidth(.65)
    c.setLineCap(1)
    xs=[41,249,456]
    ys=[27,116,129]
    for a,b in zip(xs,xs[1:]):
        c.setStrokeColor(HexColor(SEA))
        c.setFillColor(HexColor("#D6EDE9"))
        for y,h in [(18,18),(106,33)]:
            c.roundRect(a+33,y,b-a-66,h,5,stroke=1,fill=1)
    for x in xs:
        c.setFillColor(HexColor("#FFF0E1"))
        c.setStrokeColor(HexColor(WARM))
        c.roundRect(x-8,52,16,36,4,stroke=1,fill=1)
    c.setLineWidth(1.25)
    c.setStrokeColor(HexColor(INK))
    for x in xs:
        c.line(x,ys[0],x,ys[-1])
    for y in ys:
        c.line(xs[0],y,xs[-1],y)
    c.setFillColor(HexColor(INK))
    for x in xs:
        for y in ys:
            c.circle(x,y,2.9,fill=1,stroke=0)
    label(c,146,149,"parallel pair",10,SEA,"Helvetica-Bold","center")
    label(c,352,149,"next interval",10,SEA,"Helvetica-Bold","center")
    label(c,146,69,"frozen exterior",10,MUTED,anchor="center")
    label(c,264,69,"vertical interior",9,WARM,"Helvetica-Bold")
    label(c,352,5,"single horizontal line",9,SEA,anchor="center")
    c.showPage()
    c.save()


def two_cells(path):
    c=Canvas(str(path),pagesize=(500,129),invariant=1)
    c.setTitle("Two loops use one common edge")
    c.setAuthor("")
    for x in [123,250]:
        c.setStrokeColor(HexColor(INK))
        c.setFillColor(HexColor("#F2F7F7"))
        c.setLineWidth(1.5)
        c.rect(x,15,127,97,stroke=1,fill=1)
    c.setStrokeColor(HexColor(WARM))
    c.setLineWidth(3.6)
    c.line(250,15,250,112)
    c.setFillColor(HexColor(INK))
    for x in [123,250,377]:
        for y in [15,112]:
            c.circle(x,y,3,fill=1,stroke=0)
    label(c,186,60,"X",16,SEA,"Helvetica-Bold","center")
    label(c,314,60,"Y",16,SEA,"Helvetica-Bold","center")
    c.setStrokeColor(HexColor(WARM))
    c.setLineWidth(.95)
    c.line(250,89,399,89)
    label(c,404,86,"shared edge",10,WARM,"Helvetica-Bold")
    c.showPage()
    c.save()


def information_curve(path):
    import math
    c=Canvas(str(path),pagesize=(500,241),invariant=1)
    c.setTitle("The detection profile for sparse SU(2) transports")
    c.setAuthor("")
    c.setLineJoin(1)
    c.setLineCap(1)
    label(c,20,222,"Total variation",11,INK,"Helvetica-Bold")
    c.setStrokeColor(HexColor(SEA))
    c.setLineWidth(2.2)
    c.line(229,225,249,225)
    label(c,256,222,"Limit",9,SEA)
    c.setFillColor(HexColor(WARM))
    c.circle(330,225,3.4,stroke=0,fill=1)
    label(c,339,222,"Haar diagnostic",9,WARM)
    x=lambda a: 46+42*(a+4)
    y=lambda a: 39+157*a
    for t in [0,.25,.5,.75,1]:
        c.setLineWidth(.5)
        c.setStrokeColor(HexColor(RULE))
        c.line(x(-4),y(t),x(6),y(t))
        label(c,37,y(t)-3,f"{t:.2f}",8,MUTED,anchor="right")
    for a in range(-4,7):
        label(c,x(a),23,str(a),8,MUTED,anchor="center")
    c.setStrokeColor(HexColor(MUTED))
    c.setDash(3,3)
    c.setLineWidth(.75)
    c.line(x(0),y(0),x(0),y(1))
    c.setDash()
    line=c.beginPath()
    for j in range(401):
        point=-4+.025*j
        value=math.erf(math.exp(-.5*point)/math.sqrt(2))
        if j==0:
            line.moveTo(x(point),y(value))
        else:
            line.lineTo(x(point),y(value))
    c.setStrokeColor(HexColor(SEA))
    c.setLineWidth(2.)
    c.drawPath(line)
    c.setStrokeColor(HexColor("#FFFFFF"))
    c.setLineWidth(.8)
    c.setFillColor(HexColor(WARM))
    for t,u in [(-1,.90072),(0,.68378),(1,.45731),(2,.28874)]:
        c.circle(x(t),y(u),3.5,stroke=1,fill=1)
    label(c,x(.56),y(.65),"0.68269 at zero",9,INK,"Helvetica-Bold")
    label(c,252,6,"centered spacing",9,INK,anchor="center")
    c.showPage()
    c.save()


def conditional_sign(path):
    c=Canvas(str(path),pagesize=(500,254),invariant=1)
    c.setTitle("Separate sign changes of the SU(2) corrections")
    c.setAuthor("")
    c.setLineJoin(1)
    c.setLineCap(1)
    label(c,10,232,"First correction",11,INK,"Helvetica-Bold")
    x=lambda a: 48+25*a
    y=lambda a: 106+550*a
    for t in [-.10,-.05,0,.05,.10,.15]:
        c.setLineWidth(1.15 if t==0 else .45)
        c.setStrokeColor(HexColor(MUTED if t==0 else RULE))
        c.line(x(0)-6,y(t),x(17)+6,y(t))
        label(c,34,y(t)-3,f"{t:.2f}",8,MUTED,anchor="right")
    for i in range(18):
        label(c,x(i),28,str(i),8,INK,anchor="center")
    label(c,260,8,"Cube radius R",9,INK,"Helvetica-Bold",anchor="center")
    # R = 0 through 17, from the intervals in tests/tube_trace.py.
    link=[0.055556,0.082443,0.084128,0.078249,0.069263,0.058645,0.047044,0.034798,0.022103,0.009081,-0.004186,-0.017644,-0.031251,-0.044980,-0.058807,-0.072717,-0.086695,-0.100732]
    line=[0.097222,0.152224,0.162759,0.161161,0.154731,0.145819,0.135438,0.124109,0.112129,0.099680,0.086882,0.073816,0.060541,0.047097,0.033516,0.019823,0.006036,-0.007831]
    for tag,color,vals,offset in [("One link",SEA,link,226),("Line product",WARM,line,346)]:
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(1.6)
        c.line(offset,235,offset+19,235)
        label(c,offset+26,232,tag,9,color,"Helvetica-Bold")
        for i in range(17):
            c.line(x(i),y(vals[i]),x(i+1),y(vals[i+1]))
        c.setFillColor(HexColor(color))
        c.setStrokeColor(HexColor("#FFFFFF"))
        c.setLineWidth(.75)
        for i,v in enumerate(vals):
            if color==SEA:
                c.circle(x(i),y(v),3.25,stroke=1,fill=1)
            else:
                c.rect(x(i)-2.8,y(v)-2.8,5.6,5.6,stroke=1,fill=1)
    label(c,x(10)-5,y(link[10])-17,"10",9,SEA,"Helvetica-Bold",anchor="right")
    label(c,x(17),y(line[17])-17,"17",9,WARM,"Helvetica-Bold",anchor="center")
    c.showPage()
    c.save()


def landau_density(path):
    import math
    c=Canvas(str(path),pagesize=(500,208),invariant=1)
    c.setTitle("Density of one and two triangular sections")
    c.setAuthor("")

    def color(v):
        stops=((24,44,69),(39,104,131),(77,163,160),(240,232,188),(220,127,66),(142,59,55))
        s=max(0,min(5,v*3))
        j=min(4,int(s))
        return [(x+(y-x)*(s-j))/255 for x,y in zip(stops[j],stops[j+1])]

    for k,x0 in [(1,22),(2,270)]:
        Q=4*math.pi*k/math.sqrt(3)
        label(c,x0,194,"One component" if k==1 else "Two components",11,INK,"Helvetica-Bold")
        terms=[]
        for p in range(-3,4):
            for q in range(-3,4):
                terms.append(((-1)**(k*p*q)*math.exp(-Q*(p*p+p*q+q*q)/4),
                              2*math.pi*(p+q/2),-math.pi*math.sqrt(3)*q))
        for i in range(104):
            x=3*(i+.5)/104
            for j in range(72):
                y=3*(j+.5)/104
                v=sum(h*math.cos(a*x+b*y) for h,a,b in terms)
                c.setFillColorRGB(*color(v))
                c.rect(x0+i*2,43+j*2,2.05,2.05,stroke=0,fill=1)
        for i in range(4):
            label(c,x0+208*i/3,31,str(i),9,MUTED,anchor="center")
        for j in range(3):
            label(c,x0-6,40+208*j/3,str(j),9,MUTED,anchor="right")
    label(c,53,8,"Density",10,INK,"Helvetica-Bold")
    for i in range(150):
        c.setFillColorRGB(*color((i+.5)/90))
        c.rect(133+2*i,8,2.1,7,stroke=0,fill=1)
    for i in range(4):
        x=133+90*i
        label(c,x,18,("%g"%(i/2)),8,MUTED,anchor="center")
    c.showPage()
    c.save()


def gl_balance(path):
    import math
    c=Canvas(str(path),pagesize=(500,208),invariant=1)
    c.setTitle("Field and order parameter in the triangular trial")
    c.setAuthor("")
    x=lambda t:52+212*t
    y=lambda t:103+435*t
    for t in [-.15,-.10,-.05,0,.05,.10,.15]:
        c.setStrokeColor(HexColor(MUTED if t==0 else RULE))
        c.setLineWidth(.9 if not t else .5)
        c.line(x(0),y(t),x(2),y(t))
        label(c,42,y(t)-3,f"{t:.2f}" if t else "0",9,MUTED,anchor="right")
    for i in range(9):
        label(c,x(i/4),12,"%g"%(i/4),9,MUTED,anchor="center")
    Q=8*math.pi/math.sqrt(3)
    theta=1.00423895929896
    m=1/theta
    tau=.1*m/(1-.1*m)
    gamma=.07041695237260923
    pts=[[],[]]
    for i in range(601):
        t=i/300
        R,P=1.,0.
        for p in range(-4,5):
            for q in range(-4,5):
                b=p*p+p*q+q*q
                if not b:
                    continue
                f=math.exp(-Q*b/4)*math.cos(2*math.pi*(p+q/2)*t)
                R+=f
                P+=f/(Q*b)
        v=m*R*(1-tau*(P+gamma*(R-theta)))**2
        pts[0].append((x(t),y(v-m)))
        pts[1].append((x(t),y(-m*(R-1))))
    for j,(col,msg) in enumerate([(SEA,"Scaled density deviation"),(WARM,"Field deviation divided by epsilon")]):
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(1.9)
        c.setDash([] if not j else [5,2.5])
        xx=84+196*j
        c.line(xx-30,192,xx-7,192)
        label(c,xx,189,msg,10,INK,"Helvetica-Bold")
        p=c.beginPath()
        p.moveTo(*pts[j][0])
        for u,v in pts[j][1:]:
            p.lineTo(u,v)
        c.drawPath(p,fill=0,stroke=1)
    c.showPage()
    c.save()


def flux_scales(path):
    c=Canvas(str(path),pagesize=(500,246),invariant=1)
    c.setTitle("Weight change as the effective stiffness increases")
    c.setAuthor("")
    x=lambda i:42+52*(i+3)
    y=lambda v:36+336*v
    for i in range(6):
        c.setStrokeColor(HexColor(RULE))
        c.setLineWidth(.65)
        c.line(x(-3),y(i/10),x(5),y(i/10))
        label(c,34,y(i/10)-3,"%g"%(i/10),9,MUTED,anchor="right")
    for i in range(-3,6):
        label(c,x(i),22,str(i),9,MUTED,anchor="center")
    label(c,250,4,"log10 (t / Q)",10,INK,"Helvetica-Bold",anchor="center")
    for i,(ell,ink,name,dash) in enumerate([(0,INK,"0",[]),(.001,"#335F92","0.001",[5,2]),
                                              (.03,SEA,"0.03",[3,2]),(1,WARM,"1",[])]):
        c.setLineWidth(1.75)
        c.setDash(dash)
        c.setStrokeColor(HexColor(ink))
        c.line(156+i*80,229,179+i*80,229)
        label(c,184+i*80,226,name,10,INK)
        g=c.beginPath()
        for a in range(501):
            z=-3+a*8/500
            r=10**z
            v=(1+r)/(2*(1+2*ell*r)**2+4*r+8*ell*r*r)
            (g.lineTo if a else g.moveTo)(x(z),y(v))
        c.drawPath(g,fill=0,stroke=1)
    label(c,39,226,"Field flexibility",10,INK,"Helvetica-Bold")
    c.showPage()
    c.save()


def entry_law(path):
    c=Canvas(str(path),pagesize=(500,215),invariant=1)
    c.setTitle("Initial tangents allowed by the variance bounds")
    c.setAuthor("")
    x=lambda v:54+(v-.45)*2600
    y=lambda v:38+800*v
    label(c,13,195,"Mean induction",11,INK,"Helvetica-Bold")
    for i in range(5):
        t=.04*i
        c.setStrokeColor(HexColor(RULE if i else MUTED))
        c.setLineWidth(.65)
        c.line(x(.45),y(t),x(.60),y(t))
        label(c,44,y(t)-3,f"{t:.2f}" if i else "0",9,MUTED,anchor="right")
    for i in range(7):
        t=.45+.025*i
        label(c,x(t),24,f"{t:.3f}".rstrip("0"),8.7,MUTED,anchor="center")
    label(c,245,5,"Applied field",10,INK,"Helvetica-Bold",anchor="center")
    c.setStrokeColor(HexColor(MUTED))
    c.setDash([3,2])
    c.line(x(.5),y(0),x(.5),y(.166))
    c.setDash([])
    c.setLineWidth(2.1)
    c.setStrokeColor(HexColor(INK))
    c.line(x(.45),y(0),x(.5),y(0))
    label(c,x(.5)-8,147,"Onset",10,INK,"Helvetica-Bold",anchor="right")
    label(c,x(.5)-8,134,"H = 0.5",9,MUTED,anchor="right")
    a,b=2*.82332,2*.96145
    p=c.beginPath()
    p.moveTo(x(.5),y(0))
    p.lineTo(x(.6),y(.1*a))
    p.lineTo(x(.6),y(.1*b))
    p.close()
    c.setFillColor(HexColor("#BADED8"))
    c.drawPath(p,stroke=0,fill=1)
    c.setStrokeColor(HexColor(SEA))
    c.setLineWidth(1.25)
    for s in (a,b):
        c.line(x(.5),y(0),x(.60),y(.1*s))
    label(c,448,y(.1*a)-3,"1.64664",9,SEA,"Helvetica-Bold")
    label(c,448,y(.1*b)-3,"1.92290",9,SEA,"Helvetica-Bold")
    label(c,450,206,"Slope",9,INK,"Helvetica-Bold")
    label(c,x(.463),y(0)+10,"Zero induction",9,INK)
    c.showPage()
    c.save()


def two_radii(path):
    c = Canvas(str(path), pagesize=(500,171),invariant=1)
    c.setTitle("The displaced trial line")
    c.setAuthor("")
    c.setLineJoin(1)
    c.setLineCap(1)
    label(c,5,157,"A    TWO ENDS WITH INDEPENDENT STEPS",9,MUTED,"Helvetica-Bold")
    def draw(a,b,color,width=1,dash=()):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        c.setDash(list(dash))
        c.line(*a,*b)
    def point(p,col):
        c.setFillColor(HexColor(col))
        c.circle(*p,2.7,stroke=0,fill=1)
    mid = [(150,110),(361,110)]
    for x in (22,478):
        c.setFillColor(HexColor("#FBE9DA"))
        c.rect(x-14,43,28,27,stroke=0,fill=1)
    draw((22,57),(478,57),RULE,.9,(3,3))
    draw((22,57),(22,110),RULE,.8,(2,2))
    draw((478,57),(478,110),RULE,.8,(2,2))
    draw((22,110),(478,110),RULE,.8,(2,2))
    for x,y,side,end in [(22,57,1,150),(478,57,-1,361)]:
        pts = [(x,y),(x+10*side,y),(x+10*side,64),(x+24*side,64),(x+24*side,73),
               (x+51*side,73),(x+51*side,84),(x+82*side,84),(x+82*side,93),
               (end,93),(end,110)]
        for j,(a,b) in enumerate(zip(pts,pts[1:])):
            draw(a,b,WARM if j<4 else SEA,2)
        for j in (4,6,8,10):
            point(pts[j],SEA)
        point(pts[0],INK)
    draw(*mid,INK,2.2)
    point(mid[0],INK)
    point(mid[1],INK)
    label(c,255,122,"Middle, radius R",10,INK,"Helvetica-Bold","center")
    label(c,255,65,"Straight connector J",9,MUTED,"Helvetica","center")
    label(c,22,28,"First source",9,INK,"Helvetica","left")
    label(c,478,28,"Second source",9,INK,"Helvetica","right")
    for x,col,caption in [(97,WARM,"Initial walk and first offset"),(272,SEA,"Cap legs, radius r")]:
        draw((x,10),(x+17,10),col,2)
        label(c,x+23,7,caption,9,INK)
    c.showPage()
    c.save()


def angle_plot(path):
    c = Canvas(str(path), pagesize=(500,195),invariant=1)
    c.setTitle("Block size and scaled angular error")
    c.setAuthor("")
    c.setLineJoin(1)
    c.setLineCap(1)
    def line(a,b,color,width=1,dash=()):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        c.setDash(list(dash))
        c.line(*a,*b)
    label(c,3,182,"SCALED ANGLE IN RADIANS",9,MUTED,"Helvetica-Bold")
    label(c,495,182,"BETA   49,152",9,MUTED,"Helvetica-Bold","right")
    def loc(x,y):
        return 32+29*(x-2),28+(y-3.5)*31.5
    for y in range(4,9):
        line(loc(2,y),loc(16,y),RULE,.42)
        label(c,21,loc(2,y)[1]-3,str(y),9,MUTED,"Helvetica","right")
    for x in (2,4,8,12,16):
        a,b = loc(x,3.5)
        label(c,a,b-13,str(x),9,MUTED,"Helvetica","center")
    line(loc(2,3.5),loc(16,3.5),RULE)
    label(c,235,2,"Sites per side",9,INK,"Helvetica","center")
    h = 5.779941669
    line(loc(2,h),loc(16,h),INK,1,(4,3))
    label(c,448,loc(16,h)[1]-10,"Limit",9,INK)
    rows = [
        ("Identity",SEA,[4.619264,6.195882,5.709884,5.761825,5.895090]),
        ("Commuting",INK,[4.656131,6.208696,5.747610,5.743380,5.835884]),
        ("Haar",WARM,[3.882683,5.044329,5.137052,6.114369,7.474817])]
    for j,(name,col,ys) in enumerate(rows):
        pts = [loc(x,y) for x,y in zip([2,4,8,12,16],ys)]
        for a,b in zip(pts,pts[1:]):
            line(a,b,col,2.5 if j==0 else 1.25,(2,3) if j==1 else ())
        for x,y in pts:
            c.setFillColor(HexColor(col))
            if j==1:
                c.rect(x-1.7,y-1.7,3.4,3.4,stroke=0,fill=1)
            else:
                c.circle(x,y,3.4 if j==0 else 2.5,stroke=0,fill=1)
        label(c,448,pts[-1][1]+[15,2,-2][j],name,9,col,"Helvetica-Bold")
    c.showPage()
    c.save()


def screening(path):
    c = Canvas(str(path),pagesize=(500,205),invariant=1)
    c.setTitle("Conditional screening in a cubic Dirichlet region")
    c.setAuthor("")
    c.setLineJoin(1)
    c.setLineCap(1)
    def line(a,b,color,width=1,dash=()):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        c.setDash(list(dash))
        c.line(*a,*b)
    for x0,cap,name,col,vals,ticks in [
       (32,.060,"A   SCALED VARIANCE LOSS",SEA,
        [.00363407,.00721149,.01399400,.02517565,.03789292,.04638043,.05072581,.05398519],
        [(0,"0"),(.02,"0.02"),(.04,"0.04"),(.06,"0.06")]),
       (284,1,"B   FIRST SPATIAL MODE",WARM,
        [.99597244,.98408208,.93923032,.79440339,.49134610,.19451843,.05693592,.00375915],
        [(0,"0"),(.25,"0.25"),(.5,"0.50"),(.75,"0.75"),(1,"1")])]:
        label(c,x0-28,190,name,9,MUTED,"Helvetica-Bold")
        def pt(x,y):
            return x0+x*25.6,35+138*y/cap
        for y,s in ticks:
            line(pt(0,y),pt(8,y),RULE,.48)
            label(c,x0-6,pt(0,y)[1]-3,s,8.5,MUTED,"Helvetica","right")
        if x0==32:
            line(pt(0,.05507165),pt(8,.05507165),INK,.9,(3,3))
        for k,s in [(0,"1/4"),(2,"1"),(4,"4"),(6,"16"),(8,"64")]:
            label(c,pt(k,0)[0],21,s,9,INK,"Helvetica","center")
        label(c,x0+103,4,"Radius parameter c",9,INK,"Helvetica","center")
        pts = [pt(k,y) for k,y in zip([0,1,2,3,4,5,6,8],vals)]
        for p,q in zip(pts,pts[1:]):
            line(p,q,col,1.9)
        for x,y in pts:
            c.setFillColor(HexColor(col))
            c.circle(x,y,2.45,stroke=0,fill=1)
    c.showPage()
    c.save()


def color_schedule(path):
    from math import sin,cos,pi
    c = Canvas(str(path),pagesize=(500,163),invariant=1)
    c.setTitle("Memory in a two-color Gaussian plane")
    c.setAuthor("")
    c.setLineJoin(1)
    c.setLineCap(1)
    def line(a,b,col,width=.65,dash=()):
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(width)
        c.setDash(list(dash))
        c.line(*a,*b)
    def pt(x,y):
        return 30+457*x,28+104*y
    for y,txt in [(0,"0"),(.25,"0.25"),(.5,"0.5"),(.75,"0.75"),(1,"1")]:
        line(pt(0,y),pt(1,y),RULE,.5)
        label(c,25,pt(0,y)[1]-2.6,txt,8.5,INK,"Helvetica","right")
    for x in range(6):
        label(c,pt(x/5,0)[0],15,str(18*x),8.5,INK,"Helvetica","center")
    label(c,257,1,"Plane angle in degrees",9,INK,"Helvetica","center")
    # cost = 1 + (2 * 31) = 63 for all three schedules.
    for x,txt,col,dash,f in [
      (30,"62 gaps of 1",MUTED,(2,3),lambda t:cos(t)**124),
      (173,"6 gaps of 10, then 2",WARM,(),lambda t:cos(10*t)**12*cos(2*t)**2),
      (342,"Dyadic, N = 32, twice",SEA,(),lambda t:(sin(32*t)/(32*sin(t)))**4)]:
        line((x,150),(x+22,150),col,1.75,dash)
        label(c,x+29,147,txt,9,col,"Helvetica-Bold")
        p=c.beginPath()
        p.moveTo(*pt(0,1.))
        for j in range(1,1153):
            p.lineTo(*pt(j/1152,f(pi*j/2304)))
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(1.8 if col==SEA else 1.35)
        c.setDash(list(dash))
        c.drawPath(p,fill=0,stroke=1)
    c.showPage()
    c.save()


def gap_law(path):
    c=Canvas(str(path),pagesize=(500,139),invariant=1)
    c.setTitle("Second and fourth moments for different update choices")
    c.setAuthor("")
    def rule(x,y,u,v,color,width=1):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        c.line(x,y,u,v)
    for x,name,vals,top in [(5,"A    VARIANCE",[(1,"1"),(1,"1"),(.5,"0.5"),(1,"1")],1.14),
                             (257,"B    FOURTH MOMENT RATIO",[(1.5,"1.5"),(1.25,"1.25"),
                                (1.5,"1.5"),(1,"1")],1.68)]:
        label(c,x,126,name,9.5,INK,"Helvetica-Bold")
        x0=x+80
        def pt(z):
            return x0+133*z/top
        for y in [0,1]:
            rule(pt(y),13,pt(y),115,RULE,1)
            label(c,pt(y),1,str(y),8,MUTED,"Helvetica","center")
        for j,(v,txt) in enumerate(vals):
            h=103-26*j
            sub=["Reflections","Two heatbaths","Shared gap","Independent"][j]
            label(c,x,h-3,sub,9,INK)
            rule(x0,h,pt(v),h,[SEA,SEA,WARM,MUTED][j],9)
            label(c,pt(v)+6,h-3,txt,9,INK,"Helvetica-Bold")
    c.showPage()
    c.save()


def ward_support(path):
    c=Canvas(str(path),pagesize=(500,184),invariant=1)
    c.setTitle("Spatial projection of a corrected four-dimensional variation")
    c.setAuthor("")
    c.setLineCap(1)
    c.setLineJoin(1)
    def pt(x,y):
        return 28+63*x,44+33*y
    def line(u,v,col=INK,w=.6):
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(w)
        c.line(*u,*v)
    def block(x,y,b,h,col):
        c.setFillColor(HexColor(col))
        c.rect(*pt(x,y),63*b,33*h,stroke=0,fill=1)
    block(1.09,-1.08,.82,3.16,"#F1DFCA")
    block(0,0,1,1,"#C7E5DA")
    for i in range(5):
        line(pt(i,-1),pt(i,4),RULE)
        label(c,*pt(i,-1.26),("0","r","2r","3r","4r")[i],8,MUTED,"Helvetica","center")
    for i in range(-1,5):
        line(pt(0,i),pt(4,i),RULE)
        if i>=0:
            label(c,21,pt(0,i)[1]-3,("0","r","2r","3r","4r")[i],8,MUTED,"Helvetica","right")
    block(1.25,-1,.50,3,"#DEAC83")
    for (u,v,col,w) in [(.18,.14,"#83B6A9",1.15),(.82,.79,"#83B6A9",1.15),(.5,.46,SEA,2)]:
        a=[pt(u,v),pt(u+3,v),pt(u+3,v+3),pt(u,v+3),pt(u,v)]
        for start,end in zip(a,a[1:]):
            line(start,end,col,w)
        c.setFillColor(HexColor(col))
        c.circle(*a[0],2.6,stroke=0,fill=1)
    line(pt(1.20,.46),pt(1.80,.46),WARM,3.5)
    x,y=pt(2.7,.46)
    line((x-6,y+3),(x,y),SEA,1.7)
    line((x-6,y-3),(x,y),SEA,1.7)
    label(c,303,162,"SQUARES AT ONE TIME",9.5,INK,"Helvetica-Bold")
    for y,col,txt in [(135,"#C7E5DA","Bases and averaging paths"),
                      (113,"#DEAC83","Support of the leading rotation"),
                      (91,"#F1DFCA","Range of the correction")]:
        c.setFillColor(HexColor(col))
        c.rect(304,y-2,14,10,stroke=0,fill=1)
        label(c,326,y,txt,9.2,INK)
    line((303,70),(480,70),RULE,.7)
    label(c,303,51,"Only the first side of each loop",9.2,MUTED)
    label(c,303,37,"crosses the active region. The",9.2,MUTED)
    label(c,303,23,"other three sides remain fixed.",9.2,MUTED)
    c.showPage()
    c.save()


def ward_curve(path):
    from math import pi
    c=Canvas(str(path),pagesize=(500,172),invariant=1)
    c.setTitle("Two scales in the regularized integral")
    c.setAuthor("")
    c.setLineCap(1)
    c.setLineJoin(1)
    vals=[.057894042763493,.040643492085493,.025470335924308,.014883443880281,
          .008109150301304,.004209562085412,.002141213986725,
          .001079549932415,.000541994899740]
    def ln(a,b,col,w,dash=()):
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(w)
        c.setDash(list(dash))
        c.line(*a,*b)
    for i,x0,txt,col,top in [(0,31,"A    INTEGRAL",SEA,.06),
                             (1,284,"B    INTEGRAL TIMES M",WARM,.15)]:
        def pt(x,y):
            return x0+25.8*x,23+115*y/top
        label(c,x0-26,155,txt,9,MUTED,"Helvetica-Bold")
        for k in range(4):
            y=k*top/3
            ln(pt(0,y),pt(8,y),RULE,.6)
            label(c,x0-6,pt(0,y)[1]-2.5,("%.2f"%y if k else "0"),8,MUTED,"Helvetica","right")
        for j in range(0,9,2):
            label(c,pt(j,0)[0],7,str(1<<j),8.5,INK,"Helvetica","center")
        if i:
            h=11/(8*pi*pi)
            ln(pt(0,h),pt(8,h),INK,.95,(3,3))
        pts=[pt(j,v*((1<<j) if i else 1)) for j,v in enumerate(vals)]
        for a,b in zip(pts,pts[1:]):
            ln(a,b,col,1.8)
        for u,v in pts:
            c.setFillColor(HexColor(col))
            c.circle(u,v,2.4,stroke=0,fill=1)
    c.showPage()
    c.save()


def frame_comparison(path):
    """Short SU(2) windows at t=4. Recreate with coarse_faces.py."""
    import math
    c=Canvas(str(path),pagesize=(500,194),invariant=1)
    c.setTitle("Frame averaging and a dependence on the initial state")
    c.setAuthor("")
    c.setLineCap(1)
    c.setLineJoin(1)
    d=[[1.0786570669,0.4228242918,0.1205865095,0.0311997821],[0.4078105444,0.0989195658,0.0249856852,0.006205269]]
    y=[[[0.50806694,0.008978643],[0.506927153,0.008837206]],[[0.506544326,0.010117488],[0.511870018,0.010080417]],[[0.750511606,0.066588834],[1.140245265,0.429839846]]]
    colors=[SEA,"#6556A6",WARM]
    def ln(a,b,col,w,dash=()):
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(w)
        c.setDash(list(dash))
        c.line(*a,*b)
    label(c,2,180,"A    MEAN SQUARED DIFFERENCE",9,MUTED,"Helvetica-Bold")
    label(c,258,180,"B    FACE SECOND MOMENT",9,MUTED,"Helvetica-Bold")
    def p(i,v):
        return 35+62*i,23+48*(math.log10(v)+2.3)
    for v in [1,.1,.01]:
        a=p(0,v)
        ln(a,p(3,v),RULE,.6)
        label(c,29,a[1]-2.8,("%g"%v),8.4,INK,"Helvetica","right")
    for i,v in enumerate([12,48,192,768]):
        label(c,p(i,0.01)[0],7,str(v),8.4,INK,"Helvetica","center")
    for j,values in enumerate(d):
        col=[WARM,SEA][j]
        pts=[p(i,v) for i,v in enumerate(values)]
        for u,v in zip(pts,pts[1:]):
            ln(u,v,col,1.6)
        c.setFillColor(HexColor(col))
        for a,b in pts:
            c.circle(a,b,2.5,fill=1,stroke=0)
        label(c,22+j*97,157,["Ordered","Averaged"][j],8.8,col,"Helvetica-Bold")
    def pos(i,g,v):
        return 346+101*i+(g-1)*22,23+95*(v-.4)
    for v in [.5,1,1.5]:
        a=pos(0,1,v)[1]
        ln((297,a),(493,a),INK if v==.5 else RULE,.75,(3,3) if v==.5 else ())
        label(c,289,a-2.8,("%.1f"%v),8.4,INK,"Helvetica","right")
    for i,beta in enumerate([48,192]):
        label(c,pos(i,1,.5)[0],7,str(beta),8.4,INK,"Helvetica","center")
    for j,values in enumerate(y):
        col=colors[j]
        label(c,[299,361,441][j],157,["Identity","Commuting","Haar"][j],8.8,col,"Helvetica-Bold")
        for k,(m,e) in enumerate(values):
            a,b=pos(k,j,m)
            ln(pos(k,j,m-e),pos(k,j,m+e),col,1.1)
            for u in [m-e,m+e]:
                y0=pos(k,j,u)[1]
                ln((a-3,y0),(a+3,y0),col,.9)
            c.setFillColor(HexColor(col))
            c.circle(a,b,2.7,fill=1,stroke=0)
    c.showPage()
    c.save()


def arc_cooling(path):
    """Uncooled moments and variation across starts. Use chill_summary.py."""
    c=Canvas(str(path),pagesize=(500,214),invariant=1)
    c.setTitle("Window means before cooling in two SU(2) runs")
    c.setAuthor("")
    c.setLineCap(1)
    c.setLineJoin(1)
    data=[[[[0.50806694,0.008978643],[0.506544326,0.010117488],[0.750511606,0.066588834]],[[0.498111906,0.006905426],[0.505021052,0.005312534],[0.618301983,0.067564924]],[[0.500701765,0.002926304],[0.510560601,0.009183081],[0.579075533,0.03662292]],[[0.501515578,0.004984704],[0.494206467,0.004521089],[0.489666163,0.005460065]]],[[[0.506927153,0.008837206],[0.511870018,0.010080417],[1.140245265,0.429839846]],[[0.496370061,0.005592061],[0.483995869,0.002332215],[0.610146218,0.055533649]],[[0.488228065,0.009835784],[0.499484962,0.006662741],[0.580125007,0.050054911]],[[0.506812148,0.007123184],[0.486994209,0.003077819],[0.502098037,0.01066251]]]]
    def line(a,b,col,w,dash=()):
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(w)
        c.setDash(list(dash))
        c.line(*a,*b)
    colors=[SEA,"#6556A6",WARM]
    def point(a,b,j):
        c.setFillColor(HexColor(colors[j]))
        if j==0:
            c.circle(a,b,2.6,fill=1,stroke=0)
        elif j==1:
            c.rect(a-2.4,b-2.4,4.8,4.8,fill=1,stroke=0)
        else:
            p=c.beginPath()
            p.moveTo(a,b+3.5)
            p.lineTo(a+3.3,b-2.4)
            p.lineTo(a-3.3,b-2.4)
            p.close()
            c.drawPath(p,fill=1,stroke=0)
    for i,(rows,beta) in enumerate(zip(data,[48,192])):
        x=34+250*i
        label(c,x-24,197,"AB"[i]+"    BETA  "+str(beta),9.8,MUTED,"Helvetica-Bold")
        top=max(v+e for row in rows for v,e in row)
        ymax=(int(top*10+1.2))/10.
        bottom=.4
        def xy(k,j,v):
            return x+10+58*k+6*(j-1),47+130*(v-bottom)/(ymax-bottom)
        for v in (.5,(ymax+.5)/2,ymax):
            y=xy(0,0,v)[1]
            line((x-5,y),(x+201,y),INK if v==.5 else RULE,.75,(3,3) if v==.5 else ())
            label(c,x-9,y-2.8,("%.2f"%v),8,INK,"Helvetica","right")
        for k,z in enumerate(rows):
            label(c,xy(k,1,.5)[0],31,str(k+1),9,INK,"Helvetica","center")
            for j,(v,e) in enumerate(z):
                a,b=xy(k,j,v)
                if k:
                    line(xy(k-1,j,rows[k-1][j][0]),(a,b),colors[j],1.2)
                line(xy(k,j,v-e),xy(k,j,v+e),colors[j],.98)
                for w in (v-e,v+e):
                    y=xy(k,j,w)[1]
                    line((a-2,y),(a+2,y),colors[j],.8)
                point(a,b,j)
    for j,(x,txt) in enumerate([(125,"Identity"),(221,"Commuting"),(340,"Haar")]):
        point(x,11,j)
        label(c,x+9,8,txt,9,colors[j],"Helvetica-Bold")
    c.showPage()
    c.save()


def arc_levels(path):
    c=Canvas(str(path),pagesize=(500,128),invariant=1)
    c.setTitle("Disjoint intervals for each application of the trace sign")
    c.setAuthor("")
    c.setLineCap(1)
    c.setLineJoin(1)
    def pt(k):
        return 27+43*k
    for k in range(9):
        x=pt(k)
        c.setStrokeColor(HexColor(RULE))
        c.setLineWidth(.5)
        c.line(x,18,x,117)
        label(c,x,3,str(k),8.3,MUTED,"Helvetica","center")
    for a,(h,txt) in enumerate([(1,"8 increments"),(2,"4 corrections"),
                                (4,"2 corrections"),(8,"1 correction")]):
        y=23+27*a
        col=SEA if h==1 else WARM
        for i in range(0,8,h):
            x,x1=pt(i),pt(i+h)
            c.setStrokeColor(HexColor(col))
            c.setLineWidth(1.6)
            c.line(x+3,y,x1-3,y)
            c.setFillColor(HexColor(col))
            c.circle(x,y,2.7,fill=1,stroke=0)
            c.circle(x1,y,2.7,fill=1,stroke=0)
            if h>1:
                m=(x+x1)/2
                c.setFillColor(HexColor("#FFFFFF"))
                c.circle(m,y,3,fill=1,stroke=1)
                label(c,m,y+7,"D",8.2,col,"Helvetica-Bold","center")
            else:
                label(c,(x+x1)/2,y+5,"J",8.2,col,"Helvetica-Bold","center")
        label(c,394,y-3,txt,10,col,"Helvetica-Bold")
    c.showPage()
    c.save()


def toron_scan(path):
    """Values from the five-coupling series in numerics/toron_sampling.py."""
    import math
    c=Canvas(str(path),pagesize=(500,214),invariant=1)
    c.setTitle("The two-term expression and three classes of initial states")
    c.setAuthor("")
    rows=[
        [(2.041349,.023112),(.416207,.002884),(2.038804,.032238),(.416228,.004081),
         (2.037195,.035339),(.416832,.004501)],
        [(1.684585,.035712),(.477112,.004938),(1.743770,.034344),(.468150,.005023),
         (1.795578,.037861),(.460944,.005585)],
        [(1.559580,.048205),(.501901,.007640),(1.514557,.043842),(.509243,.006825),
         (1.560326,.044056),(.501832,.006837)],
        [(1.351478,.047517),(.538025,.007729),(1.341477,.048577),(.539151,.007908),
         (1.354361,.052471),(.538670,.008513)],
        [(1.132728,.055830),(.575824,.009331),(1.236685,.056044),(.559619,.009266),
         (1.257302,.051734),(.556455,.008418)]]
    colors=[SEA,WARM,"#6C55A5"]
    def point(x,y,g):
        c.setFillColor(HexColor(colors[g]))
        if g==0:
            c.circle(x,y,2.2,stroke=0,fill=1)
        elif g==1:
            c.rect(x-1.9,y-1.9,3.8,3.8,stroke=0,fill=1)
        else:
            p=c.beginPath()
            p.moveTo(x,y+2.8); p.lineTo(x-2.7,y-2); p.lineTo(x+2.7,y-2); p.close()
            c.drawPath(p,stroke=0,fill=1)
    for panel in range(2):
        left=30+254*panel
        x=lambda j:left+11.7*(j-8)
        y=(lambda v:44+79*(v-.4)) if panel==0 else (lambda v:44+401*(v-.38))
        label(c,left-18,201,("MEAN LOSS  Y","MEAN OF  exp(-Y)")[panel],9,INK,"Helvetica-Bold")
        for val in ([.5,1.,1.5,2.] if panel==0 else [.4,.5,.6,.7]):
            label(c,left-6,y(val)-2.6,f"{val:.1f}",8,MUTED,anchor="right")
            c.setStrokeColor(HexColor(RULE)); c.setLineWidth(.4)
            c.line(left-3,y(val),x(24)+7,y(val))
        lim=(.5,math.log(2))[panel]
        c.setDash(3,2)
        c.setLineWidth(.95); c.setStrokeColor(HexColor(INK))
        c.line(left-3,y(lim),x(24)+7,y(lim))
        c.setDash()
        p=c.beginPath()
        for j in range(161):
            s=8+j/10
            b=lim+(16.014045437,-2.91533339)[panel]/(4.792565285+s*math.log(2))
            (p.lineTo if j else p.moveTo)(x(s),y(b))
        c.setLineWidth(1.1); c.drawPath(p,fill=0,stroke=1)
        for k,row in enumerate(rows):
            val=8+4*k
            label(c,x(val),31,str(val),8,INK,anchor="center")
            for g in range(3):
                mid,err=row[2*g+panel]
                xx=x(val)+(g-1)*5
                c.setStrokeColor(HexColor(colors[g])); c.setLineWidth(.85)
                c.line(xx,y(mid-err),xx,y(mid+err))
                point(xx,y(mid),g)
        label(c,x(24)+17,31,"j",9,INK,"Times-Italic")
    for g,txt in enumerate(["identity","commuting","Haar"]):
        point(122+100*g,10,g)
        label(c,130+100*g,7,txt,9,INK)
    c.showPage()
    c.save()


def overlay(w, h, category, name, index, total):
    stream = io.BytesIO()
    c = Canvas(stream, pagesize=(w,h), invariant=1)
    c.setAuthor("")
    c.setTitle(name)
    left, right = w*26/210, w*184/210
    c.setLineWidth(.6)
    c.setStrokeColor(HexColor(RULE))
    c.line(left,h-49,right,h-49)
    c.line(left,47,right,47)
    label(c,left,h-39,category.upper(),8.4,SEA,"Helvetica-Bold")
    # Keep the printed date of each release stable across rebuilds.
    keys = list(TITLES)
    paper = next(k for k in keys if TITLES[k] == (category,name))
    day = "14 DEC 2026" if keys.index(paper)>=keys.index("layer-screening") else "13 DEC 2026"
    label(c,right,h-39,"REVIEW DRAFT     /     "+day,8.4,MUTED,"Helvetica", "right")
    label(c,left,30,name,8.3,MUTED)
    label(c,right,30,f"{index:02}   /   {total:02}",8.6,INK,"Helvetica-Bold","right")
    c.showPage()
    c.save()
    return PdfReader(io.BytesIO(stream.getvalue())).pages[0]


def build(key, scratch, target, cached):
    cat, name = TITLES[key]
    work = scratch/key
    work.mkdir(parents=True,exist_ok=True)
    for inp in ("layout.tex",f"{key}.tex"):
        copyfile(HERE/"papers"/inp, work/inp)
    if key == "energy-density":
        geometry(work/"diamonds.pdf")
    if key == "translations":
        seam_diagram(work/"seams.pdf")
    if key == "rotor":
        cut_diagram(work/"cuts.pdf")
    if key == "entropy":
        stripes(work/"stripes.pdf")
    if key == "exterior":
        bands(work/"bands.pdf")
    if key == "one-box":
        two_circles(work/"circles.pdf")
    if key == "loop-frame":
        routes(work/"routes.pdf")
        width_change(work/"width-change.pdf")
    if key == "log-time":
        windows(work/"windows.pdf")
        growing_gaps(work/"gaps.pdf")
    if key == "six-tori":
        corners(work/"corners.pdf")
    if key == "center-area":
        area_scale(work/"area-scale.pdf")
    if key == "su3-angle":
        su3_domain(work/"field-boxes.pdf")
    if key == "one-layer":
        layer_view(work/"layer-view.pdf")
    if key == "fixed-exterior":
        wall_view(work/"wall-view.pdf")
    if key == "wires":
        wires(work/"wire-view.pdf")
    if key == "xy-transfer":
        xy_cuts(work/"xy-cuts.pdf")
        xy_streets(work/"xy-streets.pdf")
    if key == "spin-response":
        spin_tests(work/"spin-tests.pdf")
        spin_charges(work/"spin-charges.pdf")
    if key == "anisotropic":
        rounded_paths(work/"rounding.pdf")
        winding_lines(work/"winding-lines.pdf")
    if key == "finite-loss":
        boost_bands(work/"boost-bands.pdf")
    if key == "checkerboard":
        cubic_modes(work/"cubic-modes.pdf")
        corner_curve(work/"corner-curve.pdf")
    if key == "log-rank":
        rank_curves(work/"rank-curves.pdf")
        delayed_rank(work/"delayed-rank.pdf")
    if key == "neutral":
        local_shift(work/"local-shift.pdf")
        coupled_axes(work/"coupled-axes.pdf")
    if key == "periodic":
        periodic_coefficient(work/"coefficient.pdf")
    if key == "electric":
        electric_actions(work/"actions.pdf")
    if key == "perimeter":
        spread_line(work/"spread.pdf")
    if key == "torons":
        toron_scan(work/"toron-scan.pdf")
    if key == "stacks":
        corner_paths(work/"corners.pdf")
    if key == "static":
        source_paths(work/"currents.pdf")
    if key == "coulomb":
        midpoint_force(work/"midpoint.pdf")
    if key == "columns":
        three_walks(work/"meeting.pdf")
        column_window(work/"column-window.pdf")
    if key == "grid-law":
        grid_tubes(work/"grid-tubes.pdf")
        two_cells(work/"shared-edge.pdf")
    if key == "grid-information":
        information_curve(work/"signal.pdf")
    if key == "tube-response":
        conditional_sign(work/"signs.pdf")
    if key == "magnetic-rank":
        landau_density(work/"densities.pdf")
    if key == "gl-response":
        gl_balance(work/"gl-balance.pdf")
    if key == "flux-crossover":
        flux_scales(work/"flux-scales.pdf")
    if key == "flux-entry":
        entry_law(work/"entry-law.pdf")
    if key == "tube-centers":
        two_radii(work/"two-radii.pdf")
    if key == "face-alignment":
        angle_plot(work/"angles.pdf")
    if key == "layer-screening":
        screening(work/"screening.pdf")
    if key == "color-schedule":
        color_schedule(work/"schedule.pdf")
    if key == "random-gap":
        gap_law(work/"gap-law.pdf")
    if key == "ward-flow":
        ward_support(work/"ward-support.pdf")
        ward_curve(work/"ward-check.pdf")
    if key == "finite-range":
        frame_comparison(work/"frame-comparison.pdf")
    if key == "odd-arcs":
        arc_levels(work/"arc-levels.pdf")
        arc_cooling(work/"arc-cooling.pdf")
    cmd = ["tectonic","--untrusted","--keep-logs","--color","never"]
    if cached:
        cmd.append("--only-cached")
    env = dict(os.environ,SOURCE_DATE_EPOCH="1797120000")
    subprocess.run([*cmd,f"{key}.tex"],cwd=work,env=env,check=True)
    log = (work/f"{key}.log").read_text("utf-8",errors="replace")
    for line in log.splitlines():
        if re.search(r"Overfull|LaTeX Warning|^! ",line):
            print(line)
    src = PdfReader(work/f"{key}.pdf")
    pdf = PdfWriter(clone_from=src)
    total = len(pdf.pages)
    for index,p in enumerate(pdf.pages,1):
        p.merge_page(overlay(float(p.mediabox.width),float(p.mediabox.height),
                             cat,name,index,total))
        p.compress_content_streams()
    if key == "ward-flow":
        # Keep the embedded Type 1C font programs readable by byte-level
        # inspection. Preserve each decoded program, subtype and reference.
        from pypdf.generic import DecodedStreamObject
        for page in pdf.pages:
            for ref in page["/Resources"]["/Font"].values():
                font = ref.get_object()
                if "/FontDescriptor" not in font:
                    continue
                desc = font["/FontDescriptor"]
                if "/FontFile3" not in desc:
                    continue
                obj = desc["/FontFile3"]
                if obj.get("/Subtype") != "/Type1C" or obj.get("/Filter") != "/FlateDecode":
                    continue
                data = obj.get_data()
                raw = DecodedStreamObject()
                for k,v in obj.items():
                    if k not in ("/Filter", "/Length", "/DecodeParms"):
                        raw[k] = v
                raw.set_data(data)
                pdf._replace_object(obj.indirect_reference, raw)
                if desc["/FontFile3"].get_data() != data:
                    raise ValueError("Type 1C font changed")
    pdf.metadata = None
    pdf.add_metadata({"/Title":name,"/Subject":"AI-assisted research draft for review",
                      "/Creator":"Tectonic, ReportLab, pypdf"})
    target.mkdir(parents=True,exist_ok=True)
    output = target/f"{key}.pdf"
    with output.open("wb") as file:
        pdf.write(file)
    check = PdfReader(output,strict=True)
    if len(check.pages) != total or check.metadata.title != name:
        raise ValueError("PDF round trip failed")
    print(key, "page characters", [len(p.extract_text()) for p in check.pages])


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--scratch", type=Path,default=Path("tmp/pdfs/notes"))
    p.add_argument("--output", type=Path,default=Path("output/pdf"))
    p.add_argument("--cached", action="store_true")
    p.add_argument("notes",nargs="*",metavar="NAME")
    args = p.parse_args()
    for key in args.notes or TITLES:
        if key not in TITLES:
            p.error("unknown note")
        build(key, args.scratch.resolve(), args.output.resolve(), args.cached)


if __name__ == "__main__":
    main()
