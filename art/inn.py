"""The snowbound inn. An original illustration of a fictional place.

Python 3.12. No fonts, artwork or network access needed.
    python -m pip install skia-python==144.1 numpy==2.5.5 Pillow==13.0.0
    python inn.py            # inn.webp, inn-small.webp, preview.jpg
    python inn.py --proof    # faster half-size preview.jpg only
    python inn.py --png      # also keep a lossless print
Outputs go into the ignored _render/ directory.
"""
from contextlib import contextmanager
from math import sin, cos, pi, exp, hypot
from pathlib import Path
from random import Random
import argparse

import numpy as np
from PIL import Image
import skia as sk

W, H = 2600, 1500
HERE = Path(__file__).resolve().parent / "_render"
R = Random(321461)
u, pick, chance = R.uniform, R.choice, R.random
INK, IRON, BLUE = "07182d", "111f32", "224965"
GOLD, CREAM, SNOW = "ffc165", "fff3bc", "a7d3e3"


def rgba(k, a=255):
    if isinstance(k, tuple):
        return rgba(*k)
    return (max(0, min(255, round(a))) << 24) + int(k, 16)


def grad(x, y, X, Y, *colors):
    return sk.GradientShader.MakeLinear([(x, y), (X, Y)], list(map(rgba, colors)))


def down(top, bottom, *colors):
    return grad(0, top, 0, bottom, *colors)


def ink(col, alpha, width=0):
    p = sk.Paint(AntiAlias=True)
    if isinstance(col, str):
        p.setColor(rgba(col, alpha))
    else:
        p.setShader(col)
        p.setAlphaf(min(255, max(0, alpha)) / 255)
    if width:
        p.setStyle(sk.Paint.kStroke_Style)
        p.setStrokeWidth(width)
        p.setStrokeCap(sk.Paint.kRound_Cap)
        p.setStrokeJoin(sk.Paint.kRound_Join)
    return p


def box(x, y, w, h, k, a=255):
    c.drawRect(sk.Rect.MakeXYWH(x, y, w, h), ink(k, a))


def oval(x, y, w, h, k, a=255, pen=0):
    c.drawOval(sk.Rect.MakeXYWH(x-w, y-h, w*2, h*2), ink(k, a, pen))


def dot(x, y, r, k, a=255, pen=0):
    c.drawCircle(x, y, r, ink(k, a, pen))


def line(x, y, X, Y, k, w=1, a=255):
    c.drawLine(float(x), float(y), float(X), float(Y), ink(k, a, w))


def path(points, close):
    p = sk.Path()
    p.moveTo(*points[0])
    draw = {2:p.lineTo, 4:p.quadTo, 6:p.cubicTo}
    for pt in points[1:]:
        draw[len(pt)](*pt)
    if close:
        p.close()
    return p


def shape(points, k, a=255):
    c.drawPath(path(points, True), ink(k, a))


def draw(points, k, w=1, a=255):
    c.drawPath(path(points, False), ink(k, a, w))


@contextmanager
def local(x=0, y=0, sx=1, sy=None, angle=0, clip=None):
    c.save()
    c.translate(x, y)
    if angle:
        c.rotate(angle)
    c.scale(sx, sx if sy is None else sy)
    if clip is not None:
        c.clipPath(path(clip, True), True)
    try:
        yield
    finally:
        c.restore()


def halo(x, y, rx, ry, k, a=255):
    with local(x, y, rx, ry):
        colors = [rgba(k, v*a) for v in (1, .78, .45, .21, .06, 0)]
        dot(0, 0, 1, sk.GradientShader.MakeRadial((0, 0), 1, colors))


def point(x, y, r, k, a=255):
    with local(x, y, r):
        shape([(0,-1), (.04,-.05), (.7,0), (.05,.056), (0,1),
               (-.056,.056), (-.7,0), (-.05,-.05)], k, a)


def waveline(points, step=3, rough=1, sway=1):
    """Stagger the cuts along a woodblock edge."""
    out = [points[0]]
    for (x0,y0),(x1,y1) in zip(points,points[1:]):
        d = hypot(x0-x1,y0-y1)
        n = max(1, int(d/step))
        phi = u(0, 2*pi)
        for j in range(1,n):
            t = j/n
            off = (u(-rough,rough) + sway*sin(t*d/27+phi) + sway*.6*sin(t*d/8+phi)) / d
            out.append((x0+t*(x1-x0)+off*(y1-y0), y0+t*(y1-y0)+off*(x0-x1)))
        out.append((x1,y1))
    return out


def wind(x, y, w, h, k, a):
    """Scumbled horizontal ribbons, chalk at their edges."""
    count = 27
    edge = [(x, y)]
    for i in range(1, count+1):
        t = i/count
        X = x+w*t
        Y = y-h*(sin(t*pi)**.78)*(.57 + sin(11*t)*.21 + u(-.21,.24))
        edge.append((X-w/count*.55, edge[-1][-1], X-w/count*.66, Y, X, Y))
    shape(edge+[(x+w*.23,y+h*.03)], k, a)
    for _ in range(10):
        X = x+u(-.11,.83)*w
        Y = y+u(-.03,.29)*h
        line(X,Y,X+w*u(.04,.28),Y,k,u(.5,1.6),u(.1,.66)*a)


def sky():
    box(0,0,W,H,down(0,744,"06102a","112b4d","205577","619aab","f9bd8e"))
    halo(1670,562,1030,593,"6db5c6",87)
    halo(1470,625,715,251,"ffdb95",88)
    for _ in range(1410):
        x,y = u(0,W),u(0,542)
        dot(x,y,u(.23,1.24),pick([SNOW,"e3f4db","fff7d7"]),u(16,183))
    for j in range(59):
        x,y,r = u(82,W),u(27,458),u(.9,2.15)
        halo(x,y,11*r,11*r,SNOW,53)
        dot(x,y,r,CREAM,229)
        if j%4==0:
            point(x,y,6*r,CREAM,185)
    # A sickle over the pass, with the dark side in reflected light.
    x,y,r = 1482,312,78
    halo(x,y,368,368,"c3e3e0",39)
    halo(x,y,200,200,"ffe1a4",51)
    halo(x,y,110,110,"fff5d7",46)
    for fac in (1.11,1.36,1.43,1.83):
        dot(x,y,r*fac,"ffeebe",52/fac,.94)
    with local(x,y,r,r,30):
        dot(0,0,1,"255174",72)
        shape([(0,-1),(-.55,-1,-1,-.55,-1,0),(-1,.55,-.55,1,0,1),
               (.4,1,.76,.78,.93,.39),(.34,.99,-.65,.66,-.65,-.16),
               (-.65,-.54,-.41,-.88,0,-1)],down(-.92,1,"fffde9","fff3c9","ffcf82"))
    line(1090,304,1288,211,grad(1090,304,1288,211,("fff5d4",158),(SNOW,0)),1.24)
    dot(1090,304,1.31,CREAM)
    point(1630,240,15,CREAM,231)
    halo(1630,240,36,36,CREAM,82)
    dot(1630,240,2.35,CREAM)
    for a in [(794,361,460,28,"bfd6db",46),(1029,389,416,15,"b3d5de",62),
              (1512,361,429,29,"f4c798",115),(1646,374,332,9,"ffe0aa",106),
              (1928,317,654,27,"b6d0d4",64),(831,512,796,23,"f4ce9b",103),
              (581,541,708,34,"adc9d2",73),(1278,542,563,41,"ffdaaa",159),
              (403,256,521,27,"8ab2c6",37),(2069,287,421,23,"87c4d7",45)]:
        wind(*a)


def alps():
    # The distant granite peaks and their broken snowy faces.
    back = waveline([(0,479),(833,544),(1070,439),(1336,612),(1549,510),
                     (1808,577),(2095,406),(2321,503),(2650,414)],4,3,9)
    shape(back+[(W,905),(0,905)], down(450,689,"6691ae","a7bbc0"))
    draw(back,"f2e2bc",2,141)
    ranges = [(0,443),(870,573),(1025,503),(1110,552),(1150,517),(1165,520),
              (1211,458),(1247,440),(1264,408),(1332,469),(1377,477),(1439,562),
              (1470,543),(1575,640),(1752,671),(1830,590),(1960,519),
              (2060,432),(2120,443),(2190,355),(2227,374),(2241,368),
              (2311,470),(2358,482),(2416,532),(2640,500)]
    outline = waveline(ranges,3,3,4)
    peaks = outline + [(W+40,874),(0,874)]
    shape(peaks,down(330,792,"24456c","386e8b","8db0bc"))
    draw(outline,"b6d6d7",2.5,162)
    with local(clip=peaks):
        for x,y,fac in [(1025,503,.9),(1264,408,1),(1470,543,.55),(2060,432,.86),(2190,355,1.32)]:
            with local(x,y,fac):
                face = [(-300,274),(-236,133),(-168,123),(-148,58),(-119,74),
                        (-52,7),(0,-24),(140,73),(98,59),(169,174),(69,110),
                        (65,123),(30,56),(37,119),(-6,71),(-21,127),(-83,139),(-166,233)]
                shape(waveline(face,4,5,4),down(0,226,"c2dcda","7dabc1","5888a5"))
                for edges,col in [
                    ([(0,-12),(47,8),(90,96),(6,24),(61,149),(-3,82),(-29,173),(-32,85)],"466d90"),
                    ([(-225,211),(-69,87),(-115,137),(-14,40),(-46,118),(-29,86),
                      (-56,179),(-67,149),(-107,176),(-121,226)],"6593ac"),
                    ([(5,0),(148,165),(41,73),(39,87),(3,44)],"254e72"),
                    ([(-212,216),(-112,105),(-201,169),(-58,62),(-49,57),(-120,140)],"547f99")]:
                    shape(waveline(edges,2.6,3),col,201)
                for _ in range(108):
                    X = u(-152,156)
                    Y = u(2,149)+abs(X)*.65
                    l = u(7,50)
                    dx = l*u(.14,1.36)*(1 if X>0 else -1)
                    shape([(X,Y),(X+dx,Y+l),(X+dx*.42+u(-2.3,2.3),Y+l*.53)],
                          pick(["346080","3c6d89","c6dcdc","90bac6"]),u(31,125))
        box(0,424,W,415,down(424,747,("86afba",0),("80aabc",122),("adc4c1",246)))
    for x,y,w,h in [(714,581,627,20),(1131,648,491,15),(1242,624,336,32),(1892,532,492,24)]:
        wind(x,y,w,h,"bad1cd",68)


def sheet(im):
    """Subtle two-scale paper fibres and local ink coverage."""
    w,h = im.size
    random = np.random.default_rng(78807)
    data = np.asarray(im,dtype=np.float32).copy()
    def grain(n):
        dots = random.standard_normal((h//n,w//n),dtype=np.float32)
        return np.asarray(Image.fromarray(dots).resize(im.size,Image.Resampling.BICUBIC))
    tooth = grain(2)*2.15 + grain(7)*1.4 + grain(37)*1.06 + grain(98)*.96
    dust = random.standard_normal((h,w),dtype=np.float32)
    lump = dust*3.93 + tooth + np.maximum(0,dust-2.14)*12
    # A faint cross-screen mostly visible on bright, snow-covered surfaces.
    Y,X = np.ogrid[:h,:w]
    roll = np.sin(X*1.29+Y*.48)*np.cos(Y*1.69-X*.53)
    value = np.minimum(data[:,:,1]/145,1)
    lump *= (.6+.47*value)
    lump += 3.46*roll*value
    for j,a in enumerate((1,1.01,1.09)):
        data[:,:,j] += lump*a
    return Image.fromarray(np.clip(data+.5,0,255).astype('uint8'))


def start(scale):
    global surface,c
    R.seed(321461)
    surface = sk.Surface(round(W*scale),round(H*scale))
    c = surface.getCanvas()
    c.scale(scale,scale)
    c.clear(rgba(INK))


def finish(proof=False,png=False):
    raw = surface.makeImageSnapshot().toarray(colorType=sk.ColorType.kRGBA_8888_ColorType)
    im = Image.fromarray(raw).convert("RGB")
    if not proof:
        im = im.resize((W,H),Image.Resampling.LANCZOS)
    im = sheet(im)
    if not proof:
        if png:
            im.save(HERE/"inn.png")
        im.save(HERE/"inn.webp",quality=87,method=6)
        im.crop((1090,140,2440,1490)).resize((900,900),Image.Resampling.LANCZOS).save(
            HERE/"inn-small.webp",quality=86,method=6)
    im.resize((1300,750),Image.Resampling.LANCZOS).save(HERE/"preview.jpg",quality=94,optimize=True)


def fir(x,y,h,k,wide=1):
    """Small trees. Use fewer than 30 cuts per silhouette in the distance."""
    w = h*u(.09,.215)*wide
    bend = w*u(-.2,.2)
    pts = [(x+bend,y-h)]
    for d in (-1,1):
        side = []
        for i in range(1,10):
            t = i/11
            a,b = x+bend*(1-t),y-h*(1-t)
            m = w*d*t
            side += [(a+m*u(.81,1.29),b+h*u(0,.09)), (a+m*u(.28,.74),b)]
        side += [(x+w*d*.088,y-h*.14),(x+w*d*.04,y)]
        pts += side if d<0 else side[::-1]
    shape(pts,k)


def branch(x,y,w,h,k,frost=None,gleam=0):
    """Bent bough and its snow. Each tip has a different comb of needles."""
    n = max(8,int(w/7.6))
    def xy(t):
        return (x+t*w,y+h*(1-(1-t)**2)+w*.049*sin(pi*2*t))
    corners = [xy(j/n) for j in range(n+1)]
    edge = waveline(corners,3.42,1.32,.84)
    pts = edge[:]
    for j in range(n,0,-1):
        t = j/n
        X,Y = corners[j]
        length = u(.105,.23)*w*(1.1-.52*t)
        tip = X+w*u(.028,.096)
        pts += [(tip+w*.041,Y+length*.38),(X,Y+length*.25),
                (tip,Y+length*.68),(X-.01*w,Y+length*.44),
                (tip-.041*w,Y+length),(X-w*.046,Y+length*.43)]
    pts += [(x,y+w*.13),(x,y)]
    shape(pts,k)
    if not frost:
        return
    # Flat shadows beneath each layer are broken into groups of three.
    i = R.randint(0,2)
    while i<n:
        t0,t1 = i/n,min(n,i+R.randint(2,6))/n
        X,Y = xy(t0)
        edge = [(X,Y)]
        height = w*u(.052,.116)
        m = max(4,round((t1-t0)*n*1.3))
        cap = [u(.5,1.19)*height for _ in range(m)]
        for j in range(1,m+1):
            end = j==m
            t = t0+(t1-t0)*j/m
            a,b = xy(t)
            gap = a-X
            b -= 0 if end else cap[j]
            edge += [(X+gap*.39, edge[-1][-1]-height*u(.1,.62),a-gap*.45,b-height*u(.1,.56),a,b)]
            X,Y = a,b
        belly = []
        for j in range(m,0,-1):
            a,b = xy(t0+(t1-t0)*(j-1)/m)
            lip = height*u(.12,.68)
            belly.append((a+w*.003,b+lip,a,b+lip*.37))
        shape(edge+belly,frost,205)
        draw(edge,SNOW,min(3,w*.022),gleam)
        if gleam>25:
            for j in range(m):
                a,b = xy(u(t0,t1))
                line(a,b-height*.25,a+u(1,5),b-height*.21,"a8d1e0",u(.4,1.64),gleam*.65)
        i += max(2,round((t1-t0)*n))+R.randint(0,2)


def spruce(x,y,h,w,k,frost,light=68):
    with local(x,y):
        fill = [(0,-h)]
        for j in range(1,33):
            t = j/35
            g = .64*w*t
            yy = -h*(1-t)
            fill += [(-g*.82,yy-h*.023),(-g*.99,yy+sin(j)*h*.015),(-g*.56,yy-h*.008)]
        fill += [(-a*(1+.23*cos(b*.19)),b+sin(b)*h*.012) for a,b in fill[::-1]]
        shape(fill,k,235)
        shape([(-.05*w,6),(-.039*w,-.28*h),(0,-h),(.032*w,-h*.35),(.049*w,3)],k)
        line(-.02*w,-.59*h,-.02*w,-.07*h,"90c3d7",w*.012,light*.31)
        levels = R.randint(14,20)
        for n in reversed(range(1,levels+1)):
            t = n/levels
            yy = -h*(1-.86*t)
            m = (.72*t+.16*sin(t*pi)+.056)*w
            for q in (-1,1):
                with local(0,yy+u(-.021,.021)*h,q,1):
                    length = m*u(.72,1.36)
                    shade = light*(1 if q<0 else .53)
                    fall = length*u(.16,.73)
                    branch(-w*.012,0,length,fall,k,frost if chance()>.12 else None,shade)
                    if n%2==0:
                        branch(-w*.012,-h*.014,length*.69,fall*.86,k,frost,shade*.76)
        for n in range(7):
            xx,yy = u(-w*.21,w*.21),-h*u(.25,.87)
            with local(xx,yy,pick([-1,1]),1):
                branch(0,0,w*u(.15,.33),w*.166,k,frost,light*.45)


def ridge(nodes,base,tree,size,thick,rough):
    x,y = zip(*nodes)
    xx = np.arange(-36,W+37,3)
    yy = np.interp(xx,x,y)
    for s in [11,18]:
        yy = np.convolve(np.pad(yy,(s,s),mode="edge"),np.ones(2*s+1)/(2*s+1),mode="valid")
    for period in [3,11,29,73]:
        g = np.arange(-36,W+39+period,period)
        yy += np.interp(xx,g,[u(-rough,rough)*(period/50)**.47 for _ in g])
    edge = list(zip(xx,yy))
    shape(edge + [(W+36,1350),(-36,1350)],base)
    for _ in range(thick):
        X,Y = pick(edge)
        ht = u(.2,1.3)*size
        fir(X,Y+ht*.27,ht,tree)
    return lambda X: np.interp(X,xx,yy)


def roofs(x,y,s):
    w,h = u(15,29)*s,u(13,31)*s
    mid = x+.32*w
    rise = .43*w
    box(x,y-h,w,h,"193550")
    box(x,y-h,w*.58,h,pick(["43556b","47748a","99775d","728892"]))
    shape([(x,y-h),(mid,y-h-rise),(x+w*.58,y-h)],"506474")
    shape([(mid,y-h-rise),(mid+w*.42,y-h-rise),(x+w+2,y-h+1),(mid+.34*w,y-h+1)],"1d3d55")
    line(x-1,y-h+1,mid,y-h-rise,"88b4c2",2*s)
    line(mid,y-h-rise,x+w*.72,y-h-rise,"a7bfc2",1.6*s)
    for i in range(2):
        for j in range(3):
            if chance()<.69:
                X,Y = x+w*(.08+j*.29),y-h*(.75-.36*i)
                box(X,Y,w*.124,h*.17,pick(["f8cb7c","cf885c","ffe1a2"]),u(109,245))
                halo(X,Y,w*.44,w*.44,GOLD,43)


def woods():
    far = ridge([(0,455),(680,493),(971,628),(1191,602),(1450,673),
                 (1611,715),(1971,621),(2450,508),(2600,574)],
                down(619,819,"407893","98b5bd"),"497d99",23,2038,8)
    for _ in range(785):
        x = u(730,2500)
        y = far(x)+u(22,208)
        line(x,y,x+u(5,76),y,"c5d5cc",u(.5,2.8),u(5,36))
    ridge([(0,565),(607,613),(855,665),(1111,709),(1380,711),(1580,769),
           (1813,737),(2328,544),(2600,587)],down(634,890,"295571","6e9daf"),
          "33617e",37,1877,6)
    for _ in range(401):
        x = u(929,1655)
        y = 721+u(-14,40)+sin(x/67)*13
        if chance()<.79:
            box(x,y,u(.5,4),u(.7,2.5),pick([CREAM,GOLD,"b68365"]),u(73,225))
    ridge([(0,289),(467,469),(780,641),(989,716),(1208,767),(1591,815),
           (2052,708),(2298,667),(2600,458)],down(690,1015,"1e4260","42798e"),
          "1e4562",49,1867,9)
    for _ in range(406):
        x = u(987,1549)
        y = 780+.05*(x-980)+u(0,67)+13*sin(x/30)
        if chance()<.58:
            fir(x,y,u(10,47),"183752")
        else:
            roofs(x,y,u(.1,.67))
    # Tiny bell tower at the distant turn in the pass.
    for x,y,s in [(1235,846,1.11),(1094,841,.64)]:
        with local(x,y,s):
            box(0,-67,18,67,"6d6662")
            box(11,-67,7,67,"273f51")
            shape([(-3,-61),(4,-71),(9,-107),(14,-71),(21,-61)],INK)
            line(-2,-62,4,-71,"7fabb9",1.5)
            line(9,-106,9,-113,INK,1.3)
            dot(9,-106,1.2,GOLD)
            for z in (3,8,14):
                box(z,-56,2,6,"edb772")
            line(0,-46,17,-46,"a6a79d",1.2)
            dot(6,-40,3.8,"ffd481")
            halo(6,-40,14,14,GOLD,46)
            box(17,-26,27,26,"424f57")
            shape([(13,-21),(23,-39),(50,-39),(42,-21)],"11314b")
            line(16,-26,23,-39,SNOW,1.3)
            for z in [22,28,35]:
                box(z,-17,2.4,9,"ffcd7e")
    for _ in range(99):
        x = u(976,1472)
        roofs(x,842+u(-12,29)+sin(x/32)*8,u(.34,1.1))
    box(860,732,1030,227,down(732,956,("759db2",0),("8cb4bb",112),("80a8bd",0)))
    ridge([(0,411),(355,519),(654,649),(827,786),(1249,887),(1462,864),
           (1826,924),(2190,787),(2562,715)],down(765,1021,"09253f","295674"),
          "0f304b",79,1027,12)
    # Beyond the inn a wall of spruces opens onto the valley.
    for x,y,h,w in [(1314,1032,232,47),(1354,1038,330,76),(1429,1028,472,102),
                    (1471,1100,337,88),(2295,1017,544,134),(2390,1104,422,119),
                    (2452,1077,802,159)]:
        spruce(x,y,h,w,"0c283e","264e66",68)
    for _ in range(132):
        x = u(32,2484)
        if 1097<x<1385 or 1503<x<2185:
            continue
        y = 1021+u(-79,63)
        h = u(79,251)+max(1190-x,0)*.47
        fir(x,y,h,pick(["081932","0d2237","0c283f","122b43"]))
    for x,y,h,w in [(1018,1057,302,69),(1147,1067,224,52),(1237,1074,193,51),
                    (1388,1083,303,82),(1470,1096,369,77),(2213,1103,319,92),
                    (2326,1120,442,119),(2408,1074,617,131)]:
        spruce(x,y,h,w,"0b2338","20475f",79)


# The position of the front right post is fixed. All the joinery, eaves,
# dormers, snow, stairs and gallery rails share the same two vanishing points.
def view(X,Y,Z):
    dx = X-460
    d = 1-.00028*dx+.00047*Z
    return (1910+(.983*dx+.705*Z)/d, 910+(Y-477)/d)


@contextmanager
def plane(fn):
    src = [(0,0),(580,0),(580,620),(0,620)]
    m = sk.Matrix()
    if not m.setPolyToPoly(src,[view(*fn(x,y)) for x,y in src]):
        raise ValueError("Degenerate face")
    c.save()
    c.concat(m)
    try:
        yield
    finally:
        c.restore()


def front(z=0):
    return plane(lambda x,y:(x,y,z))


def side(x=460):
    return plane(lambda z,y:(x,y,z))


def slab(top):
    return plane(lambda x,z:(x,top,z))


def blocks(points,k):
    shape([view(*p) for p in points],k)


def timber(x,y,w,h,col="3a2a31",edge="af744f",horizontal=False):
    shade = (grad(x,0,x+w,0,"19202b",col,col,"162032") if not horizontal
             else down(y,y+h,"172234",col,col,"1b2031"))
    box(x,y,w,h,shade)
    if horizontal:
        line(x,y+1,x+w,y+1,edge,1.6,177)
        line(x,y+h-1,x+w,y+h-1,"130f20",2)
    else:
        line(x+1,y,x+1,y+h,edge,1.6,168)
        line(x+w-1,y,x+w-1,y+h,INK,2.4)
    for _ in range(round((w+h)/8)):
        xx,yy = x+u(.04,.95)*w,y+u(.04,.95)*h
        dx,dy = min(w+x-xx,u(3,48)),min(h+y-yy,u(3,48))
        line(xx,yy,xx+(dx if horizontal else 0),yy+(0 if horizontal else dy),
             pick(["190f21",edge]),u(.36,1.36),u(38,124))


def arch(x,y,w,h,d):
    r = w*.5
    return [(x-r,y+h),(x-r,y+d),(x-r,y+.45*d,x-r*.55,y,x,y),
            (x+.55*r,y,x+r,y+.45*d,x+r,y+d),(x+r,y+h)]


def little_lamp(x,y,s=1):
    with local(x,y,s):
        halo(0,0,51,54,"ff8632",122)
        halo(0,0,25,33,"ffd578",136)
        shape([(-9,-9),(9,-9),(6,10),(-6,10)],"fff6be")
        shape([(-11,-10),(-3,-16),(0,-22),(3,-16),(11,-10)],"2d2023")
        dot(0,-19,2.3,"d18849")
        for i in (-1,1):
            line(9*i,-10,6*i,10,"52302c",1.75)
        line(-7,11,7,11,"21202c",3.6)
        line(0,-9,0,9,"dd8641",1.13)
        dot(0,14,2.1,"443439")
        line(-7,9,7,9,"cf8145",1.9)
        line(-11,-10,11,-10,GOLD,1.3)
        halo(0,0,22,22,"ffdf75",85)


def curtain(x,y,w,h,tone="9b4026"):
    with local(x,y,w,h):
        shape([(0,0),(.98,0),(.92,.27,.71,.45,.38,.59),(.46,.7,.64,.86,.8,1),(0,1)],tone,208)
        for i in range(1,5):
            draw([(i*.19,.01),(i*.18,.25,i*.146,.42,i*.069,.59),
                  (i*.066,.76,i*.126,.83,i*.151,1)],"762a28",.046,154)
        line(0,.58,.47,.59,"ffb35b",.045)


def shutter(x,y,w,h,blue):
    box(x,y,w,h,"121f30")
    k = "345567" if blue else "683635"
    box(x+1,y+1,w-2,h-2,k)
    for j in range(2):
        yy = y+4+h*j*.47
        box(x+2,yy,w-4,h*.414,"182b3a" if blue else "47262c")
        for i in range(round(h*.088)):
            line(x+3,yy+i*4.27,x+w-3,yy+i*4.27,"918376" if blue else "c36c42",1.45,152)
    line(x+1,y,x+1,y+h,"efab62",1.1,143)
    for t in (.08,.81):
        box(x-1,y+t*h,w*.66,2,"211f2a")
        dot(x+w*.55,y+t*h+1,1.34,"bc8a59")


def room(x,y,w,h,lit=1,curve=0,kind=0):
    """Glass in individual rooms with shutters, folded curtains and table lamps."""
    r = w/2
    outline = arch(x,y,w,h,curve)
    dark = "241e28"
    if lit:
        halo(x,y+h*.51,w*1.57,h*1.13,"ff8831",92*lit)
    shape(outline,dark)
    draw(outline,"261f29",15)
    draw(outline,"b87949" if lit else "4a5560",9)
    draw(outline,"493037" if lit else INK,6)
    draw(outline,"fec574" if lit else "496174",1.4,185)
    with local(clip=outline):
        if lit:
            bright = down(y,y+h,"d67730","ffe699","fff3bc","ffc15e","ef7b29")
            if lit<.83:
                bright = down(y,y+h,"91402e","d97132","ffc062","e59349","9a3928")
            box(x-r,y,w,h,bright)
            halo(x+w*.14,y+h*.59,w*.55,h*.67,"fff8be",189*lit)
            for j in range(7):
                box(u(x-r,x+r),y,w*u(.016,.072),h,"bd5629",u(16,56))
            if kind in (0,1,3):
                curtain(x-r,y,w*u(.25,.51),h)
                curtain(x+r,y,-w*u(.24,.49),h)
            if kind==2:
                for k in range(4):
                    line(x-r,y+k*h*.23,x+w*.12,y+k*h*.23,"542b26",4)
                    for j in range(7):
                        xx = x-r+j*w*.086
                        hh = h*u(.08,.21)
                        box(xx,y+(k+1)*h*.23-hh,w*.069,hh,pick(["81402b","632a27","ab562d"]),224)
            if kind in (1,2,4):
                X = x+w*pick([-.25,.25])
                Y = y+h*.71
                box(X-1.2,Y,2.4,h*.154,"663228")
                oval(X,Y+h*.136,w*.12,2,"76382a")
                shade = [(X-w*.104,Y-h*.14),(X+w*.104,Y-h*.14),
                         (X+w*.173,Y),(X-w*.173,Y)]
                shape(shade,"fff2b1")
                halo(X,Y-4,w*.3,w*.29,"fff6c5",142)
                draw(shade+shade[:1],"9f4a2a",1.35)
                box(x-r,Y+h*.155,w,h*.16,"8b3826")
            if kind==3:
                line(x,y,x,y+h*.4,"5b3427",1.68)
                dot(x,y+h*.4,6.77,"fff4bf")
                halo(x,y+h*.39,28,28,"fffbb0",128)
                shape([(x-w*.19,y+h*.36),(x,y+h*.28),(x+w*.19,y+h*.36)],"833329")
        else:
            box(x-r,y,w,h,down(y,y+h,"0f233a","416380","17334c"))
            shape([(x+w*.06,y),(x+r,y),(x-r,y+h),(x-r,y+.76*h)],"a5c7c6",39)
        for t in (-.5,0,.5):
            line(x+t*r,y,x+t*r,y+h,"54302c" if lit else INK,4 if not t else 2)
            line(x+t*r+1.8,y,x+t*r+1.8,y+h,GOLD,1,154 if lit else 54)
        for t in (.26,.57,.84):
            box(x-r,y+h*t,w,3.2 if t==.26 else 2,"522627" if lit else INK)
            if lit:
                line(x-r,y+h*t-.8,x+r,y+h*t-.8,GOLD,1.2,222)
        if lit:
            box(x-r,y,w,h,down(y,y+h,("582422",97),("ecc06b",0),("68909e",0),("a22023",35)))
    box(x-r-9,y+h,w+18,7,"221f2a")
    line(x-r-9,y+h,x+r+9,y+h,"ebb171" if lit else "658a9c",2.3,226)
    if lit:
        halo(x,y+h*.49,w*1.17,h*.87,"ffad42",lit*54)


def doorway():
    x,y,w,h = 230,446,120,153
    opening = arch(x,y,w,h,48)
    halo(x,y+97,222,208,"ff9f45",161)
    draw(opening,"2f2123",29)
    draw(opening,"ac6238",19)
    draw(opening,"f9aa50",14)
    draw(opening,"70352a",9.1)
    draw(opening,"ffc56e",2.36)
    shape(opening,down(y,y+h,"bf5028","ffd46e","fffbd3","ffdf70"))
    for a in np.linspace(.04,pi-.04,11):
        line(x,y+48,x+cos(a)*61,y+48-sin(a)*48,"783526",2.78)
    for r in (24,41):
        draw([(x+r*cos(a),y+48-.79*r*sin(a)) for a in np.linspace(0,pi,31)],"733429",2.6)
    box(x-61,y+45,122,6,"63312a")
    line(x-62,y+45,x+62,y+45,GOLD,1.9)
    # The adjoining room is visible through the open half of the door.
    for t in (-53,-29,-4):
        line(x+t,y+52,x+t,y+h,"803429",3)
    for t in (75,98,122):
        box(x-61,y+t,60,2.3,"813729")
    box(x-60,y+119,58,34,"69312a")
    box(x-52,y+125,42,22,"3c2329")
    line(x-51,y+146,x-13,y+146,"aa6238",2.4)
    box(x-4,y+49,6,h-49,"572528")
    box(x+3,y+53,5,h-53,"c47237")
    line(x+11,y+53,x+11,y+h,"fff9b5",3)
    line(x+14,y+67,x+44,y+67,"d58135",2)
    line(x+31,y+53,x+31,y+66,"794128",1.85)
    dot(x+31,y+69,5,"fffcec")
    dot(x-10,y+110,3.3,"ffd576")
    shape([(x+57,y+50),(x+35,y+59),(x+35,y+151),(x+57,y+h)],"76302a")
    shape([(x+57,y+55),(x+39,y+62),(x+39,y+118),(x+57,y+121)],"ffac42")
    line(x+40,y+93,x+57,y+91,"74372a",2.8)
    line(x+47,y+59,x+47,y+121,"74372a",2.8)
    halo(x+13,y+108,61,92,"fff5a4",116)
    for X in (151,309):
        line(X-8,459,X+9,459,"402228",3.6)
        line(X,457,X,482,"44262b",2)
        little_lamp(X,498,1.24)
    # A cat on the warm threshold, tail curling along the stone.
    with local(x+18,596):
        k = "31212a"
        shape([(-6,0),(-8,-5,-5,-8,-3,-14),(-5,-18),(-5,-24),
               (-1,-21),(3,-21),(6,-24),(6,-18),(4,-14),(5,-10,12,-2,8,0)],k)
        draw([(4,-1),(12,2,23,-5,24,.5),(24,3,21,3,19,2)],k,2.67)
        line(-4,-13,4,-13,"bd4930",1.44)
        dot(-1,-12,.88,GOLD)


def gallery(length):
    timber(-10,409,length+20,25,"552c29","dc924d",True)
    box(-11,414,length+22,3,"c47e47")
    box(-12,429,length+24,4,INK)
    for j in range(3):
        line(-15,404+j*3,length+15,404+j*3,"391e26",3)
    n = round(length/14)
    for i in range(n):
        x = (i+.5)*length/n
        with local(x,382,1,1):
            shape([(-5,-20),(5,-20),(2,-12),(5,-9),(4,1),(1,5),
                   (2,11),(5,16),(5,22),(-5,22),(-5,16),(-2,11),
                   (-1,5),(-4,1),(-5,-9),(-2,-12)],"37212a")
            line(-2.5,-11,-2.5,-2,"c37940",1.62)
            dot(0,-5,1.3,"f7b966",197)
            line(-3,14,3,14,"93502f",2)
    for j in range(5):
        x=j*length/4
        timber(x-6,354,12,54,"582e2b")
        dot(x,353,6.2,"37202b")
        line(x-7,353,x+7,353,"a8c5cb",3.9)
    box(-15,360,length+30,7,"48242a")
    line(-15,365,length+15,365,"e69650",1.92)
    line(-15,359,length+15,359,"a9cbd3",3.5)
    for n in range(4):
        lo,hi = length*n/4,length*(n+1)/4
        for j in range(49):
            t = j/49
            xx = lo+(hi-lo)*t
            yy = 363+24*sin(pi*t)
            line(xx,yy-1,xx+u(-12,10),yy+u(1,12),pick(["172b32","204046","0b1c29"]),u(2.2,4.56))
            if j%7==0:
                dot(xx,yy+6,3,"a53929")
                dot(xx,yy+5,1.42,"fcaf4c")
            if j%5==0:
                dot(xx,yy+1,1.82,"fff3a7")
                halo(xx,yy+1,8,8,"ff9a32",134)
    for i in range(104):
        x,y = u(-10,length+6),u(357,359)
        line(x,y,x+u(1,15),y,"c6d5cc",u(.77,4),u(109,197))


def wall(length,main):
    body = "985937" if main else "475364"
    box(0,238,length,383,down(238,620,"192536",body,body,"4c3030","996040" if main else "334356"))
    for y in range(246,615,12):
        line(0,y,length,y,IRON,1.41,146)
        line(0,y+1.5,length,y+1.5,"eda767",.96,112)
    for i in range(388):
        x,y = u(0,length),u(240,604)
        line(x,y,min(length,x+u(3,44)),y,pick(["e49b64",INK]),u(.67,1.68),u(16,65))
    box(0,242,length,98,down(242,340,("07172b",223),("15162a",0)))
    box(0,412,length,107,down(412,519,("0d1826",234),("141728",0)))
    locs = [72,174,286,388] if main else [58,171,280,390,504]
    lights = [1,.62,1,.85] if main else [.96,.66,0,.94,.6]
    for i,x in enumerate(locs):
        shutter(x-47,278,16,93,not main)
        shutter(x+31,278,16,93,not main)
        room(x,277,54,97,lights[i],6,i%4)
    if main:
        for x in (71,389):
            room(x,459,87,113,1,25,1 if x<200 else 2)
        doorway()
    else:
        for i,x in enumerate(locs):
            room(x,458,84,119,[1,.94,1,.76,.68][i],19,[3,1,4,0,2][i])
    for x in ([5,130,330,455] if main else [5,114,225,335,446,555]):
        timber(x-8,422,16,190,"663328","eba458")
        box(x-11,438,22,9,"40282c")
        box(x-13,445,26,4,"996242")
        for t in (-1,1):
            draw([(x,481),(x,461,x+16*t,444,x+t*31,441)],"34232b",7.31)
            draw([(x+3*t,476),(x+4*t,460,x+16*t,448,x+t*31,444)],"ae6336",1.75)
    box(0,600,length,19,"152739")
    line(0,600,length,600,"997760",4)


def gable():
    area = [(-5,233),(230,-8),(465,233),(465,257),(-5,257)]
    with local(clip=area):
        shape(area,down(0,251,"122840","23495c","52636c","314654"))
        for x in range(0,461,12):
            box(x,0,12,259,pick(["102438","223640","bd894e","345f79"]),u(25,97))
            line(x+.5,0,x+.5,257,INK,1.57,198)
            line(x+2.3,0,x+2.3,257,"b6b99a",.88,113)
        for x in (79,143,230,317,381):
            timber(x-8,0,16,255)
        for d in (-1,1):
            line(230,54,230+180*d,246,"231e2a",13)
            line(230,60,230+175*d,247,"b07144",2.7)
        for i in range(340):
            x,y = u(0,460),u(29,248)
            line(x,y,x,y+u(1,26),pick(["b89259","152536"]),u(.55,1.8),u(14,95))
        # A fan of lights with a carved hub.
        with local(230,166):
            halo(0,0,137,127,"ff9c3d",101)
            for r,k in [(62,"1b2131"),(57,"a36335"),(54,"42232a"),(50,"ffc665"),(48,"6f3023"),
                        (44,down(-43,46,"ca6727","ffd67a","fff7b7","e78631"))]:
                dot(0,0,r,k)
            for j in range(16):
                a = j*pi/8
                line(0,0,47*cos(a),47*sin(a),"763329",2.7)
                dot(58*cos(a),58*sin(a),1.65,"f9af54")
            dot(0,0,30,"8d422a",255,2.6)
            dot(0,0,19,"6d3727")
            dot(0,0,16,"fff2a7")
            line(-16,0,16,0,"ad5029",2)
            line(0,-16,0,16,"ad5029",2)
            halo(0,0,76,76,"ffb02c",69)
            halo(-3,-4,50,50,"ffed8d",50)
        for x in (115,345):
            shape(arch(x,174,22,48,10),INK)
            shape(arch(x,176,16,43,8),down(176,219,"d17633","ffd976","f1943f"))
            line(x,176,x,218,"672e24",2.1)
            line(x-9,192,x+9,192,"672e24",2.1)
            box(x-15,219,30,4,"c57a3e")
            halo(x,197,44,64,"ff8531",49)
        timber(-1,237,466,21,"593128","c6773d",True)
        line(-1,254,463,254,"e5924f",2.8)
        for i in range(2,465,15):
            shape([(i,244),(i+4,241),(i+8,244),(i+4,247)],"ffbf63",208)
        # Deep triangular shadow beneath the overhang.
        for d in (-1,1):
            shape([(230,0),(230+d*264,261),(230+d*248,291),(232,58)],INK,141)


def joinery():
    with side():
        wall(560,False)
    with front():
        wall(460,True)
        gable()
    # Snow on old stone steps. We see their fronts from below the landing.
    for j in range(4):
        w,z = 70+j*8,-14*(j+1)
        with front(z):
            box(230-w,599+j*5,w*2,7,"372c32")
            line(230-w,599+j*5,230+w,599+j*5,"dda76d",2.66)
            line(230-w,599+j*5,216,599+j*5,"89a7b7",2.4)
            line(294,599+j*5,230+w,599+j*5,"8aacbf",2.4)
        with side(230+w):
            box(z,599+j*5,-z,7,"192538")
    # The gallery wraps around the corner post.
    blocks([(-16,431,-43),(503,431,-43),(460,409,0),(0,409,0)],"2e2027")
    blocks([(503,431,-43),(503,431,570),(460,414,560),(460,414,0)],"211f29")
    with side(502):
        gallery(570)
    with front(-42):
        gallery(501)
        timber(491,236,14,193,"613126")
        timber(-6,240,12,188,"733e2b")
    with side(502):
        timber(-42,240,43,189,"2b2a30")
        for j in range(-36,0,10):
            line(j,242,j,429,"97623e",1.6)
        timber(551,260,12,158,"27313c")


def dormer(z,lit):
    # The dormer is let into the slope. Its ridge and cheeks turn at 90 degrees.
    x,top,w = 461,76,66
    rear = top+248
    eave = top+w
    blocks([(rear+w,eave,z-w),(x,eave,z-w),(x,213,z-w),(rear+w,148,z-w)],"283144")
    blocks([(rear,top,z),(x+14,top,z),(x+14,eave+11,z-w-11),(rear+w+4,eave+11,z-w-11)],"152a3b")
    blocks([(rear,top-9,z),(x+14,top-9,z),(x+14,eave+3,z-w-11),(rear+w+4,eave+3,z-w-11)],"82a9be")
    with side(x):
        outline = [(z-w,216),(z-w,142),(z,top),(z+w,142),(z+w,216)]
        shape(outline,down(94,216,"122235","5d453d"))
        for j in range(-61,62,10):
            line(z+j,top+abs(j)+7,z+j,214,INK,1.55)
        room(z,130,69,78,lit,13,0)
        box(z-w-5,213,w*2+10,6,INK)
        line(z-w-7,214,z+w+7,214,"91b5c2",3.7)
        dot(z,107,5,"f8cd76")
    with side(x+14):
        edge = [(z-w-15,top+w+15),(z,top),(z+w+15,top+w+15)]
        draw(edge,INK,19)
        draw(edge,"97674d",5)
        draw([(X,Y-7) for X,Y in edge],"adcbd6",10)
        for d in (-1,1):
            for j in range(6):
                if j%3 or chance()<.41:
                    X,Y = z+d*(64+j*4),top+58+j*4
                    line(X,Y,X,Y+u(8,31),"cfe3e2",u(.88,2.84),201)


def roof():
    # A snowpack with wind-polished ridges, running from ridge to eave.
    blocks([(526,266,-68),(526,282,-68),(526,282,618),(526,266,618)],INK)
    blocks([(458,236,0),(526,275,-68),(526,275,618),(458,236,560)],INK)
    with side(526):
        box(-68,259,686,23,"1d2432")
        box(-68,262,686,3,"c37b42")
        for z in range(-54,608,33):
            box(z,265,16,27,"192131")
            line(z,288,z+13,288,"c98b54",1.6)
    deck = lambda X,Z:(X,X-248,Z)
    with plane(deck):
        box(230,-68,296,686,grad(238,50,517,-1,"8db3c7","6292ae","437597","74a1b8"))
        for _ in range(1480):
            x,z = u(233,526),u(-68,612)
            end = min(x+u(.6,53),526)
            line(x,z,end,z+u(-.73,.73),pick(["cbe1df","427b97","214d70"]),u(.56,2.47),u(8,66))
        for j in range(8):
            z = 79*j-34
            draw([(248,z),(324,z+4,345,z-5,480,z-3)],"c3dadd",3.3,49)
        for z in (69,251,458):
            shape([(356,z-66),(454,z-68),(490,z-26),(510,z+116),(368,z+96)],"2a506a",111)
    with plane(lambda Z,D:(230+D,-18+D,Z)):
        box(-68,0,686,7,"cce4e7")
        for _ in range(137):
            x = u(-67,587)
            line(x,3,x+u(3,23),3,"e4efdb",u(2,8),144)
    chimney()
    for z,lit in [(458,.69),(251,.17),(69,1)]:
        dormer(z,lit)
    # The snowy lip and the line of hanging icicles.
    with side(526):
        edge = waveline([(-68,259),(617,259)],5,1.2,2.2)
        shape([(-68,247),(617,247)]+edge[::-1],down(246,263,"95bfce","72a1b6","acc9d0"))
        draw(edge,"c5dfdc",1.9,214)
        for j in range(147):
            x,y = pick(edge)
            h = u(4,43)*u(.16,1.21)
            shape([(x-1.6,y),(x+2.4,y),(x-.3,y+h)],"b4d7df",u(99,226))
        for j in range(23):
            x,y = pick(edge)
            shape([(x-3.4,y),(x+4.1,y),(x-1.3,y+u(16,60))],"beeced",143)
    # Carved bargeboards, projecting beyond the facade.
    for d in (-1,1):
        blocks([(230,13,-69),(230,13,2),(230+296*d,300,2),(230+296*d,300,-69)],"141d2a")
        for j in range(9):
            x,y = 230+d*(38+j*28),55+j*28
            blocks([(x,y,-69),(x+d*10,y+10,-69),(x+10*d,y+8,0),(x,y,0)],"582e29")
    with front(-68):
        for d in (-1,1):
            with local(230,-19,d,1):
                with local(0,0,1,1,45):
                    timber(0,4,435,29,"793a28","da8e49",True)
                    line(0,15,433,15,"fdc467",3)
                    line(0,28,433,28,"bc713c",1.68)
                    for j in range(17,431,22):
                        shape([(j-9,29),(j,44),(j+9,29)],"462425")
                        dot(j,32,3,"d68a4b")
                for j in range(20,298,19):
                    dot(j,j+22,2.58,"ffe086")
                    halo(j,j+22,12,12,"ffb63a",115)
                # Each cap of snow swells and recedes separately.
                edge = [(0,0)]
                for j in range(23):
                    x = (j+1)*13
                    edge.append((x-8,x-8+u(0,9),x,x+u(-3,6)))
                shape(edge+[(304,296),(302,278),(296,270),(0,-27)],
                      grad(0,0,19,-19,"719eb5","adcdd6","d0e2df"))
                draw(edge,"dbebe0",2.44,226)
                for j in range(83):
                    x = u(4,303)
                    if chance()>.45 and x<240:
                        continue
                    h = u(4,29)*(1.71 if x>260 else 1)
                    shape([(x-2,x-3),(x+2,x-1),(x,x+h)],"c5e1e3",u(99,211))
                shape([(291,288),(302,301),(318,289),(308,303),(309,321),(294,312)],
                      "4d2a29")
        shape([(210,-22),(229,-55),(250,-22),(230,-8)],"b5d4da")
        shape([(207,1),(230,-28),(253,1),(230,44)],"40222a")
        shape([(217,4),(230,-16),(243,4),(230,26)],"d0894c")
        dot(230,4,7,"643529")
        dot(230,4,3,"ffdb82")


def chimney():
    x,z = 251,271
    X,Y = view(x+34,-117,z+30)
    # Ribbons of pale woodsmoke traced out by the prevailing wind.
    with local(X,Y):
        plume = [(0,0),(-12,-62,105,-42,107,-92),(109,-134,62,-138,103,-165),
                 (148,-193,316,-166,327,-224),(340,-227,338,-156,252,-139),
                 (192,-121,168,-154,173,-102),(178,-55,149,-4,64,-4),(28,-4,13,-8,0,0)]
        shape(plume,down(-215,0,("d3e8eb",0),("b3ccd3",61),("eadac1",128)))
        for j in range(7):
            off = j*3
            draw([(-10+off,0),(3,-41,121+off*2,-22,122+off*2,-92),
                  (121+off*2,-154,71+off*2,-153,223+off,-166)],
                 down(-167,-7,("d1e0df",0),("c9dfdf",22),("efddbd",117)),u(1.7,5))
    for pn,a,w,end0,end1 in [(side(x+74),z,71,77,77),(front(z),x,74,3,77)]:
        clip = [(a-14,-153),(a+w+14,-153),(a+w+14,end1),(a+w,end1),(a,end0),(a-14,end0)]
        with pn, local(clip=clip):
            box(a,-119,w,198,down(-118,58,"192639","62403b","2a3648"))
            for j in range(15):
                y = -104+j*11
                box(a,y,w,1.47,"1b293b")
                for k in range(4):
                    xx = a+(k+j%2*.5)*19
                    if xx>a+w:
                        continue
                    box(xx,y+1,min(a+w-xx,18),9,pick(["4e2d2b","9a5e44","1a324c"]),u(30,137))
            box(a-7,-126,w+14,21,"18273a")
            box(a-7,-112,w+14,3,"854c35")
            line(a-9,-128,a+w+8,-128,"9cbfcf",11)
            for i in range(16):
                xx = u(a-9,a+w-5)
                line(xx,-130,xx+u(2,13),-130,"d0e2d9",u(3,12),194)
        line(*view(x+74,-106,z),*view(x+74,77,z),"bb8062",1.8,189)
    draw([view(x-3,6,z-5),view(x+73,81,z-5),view(x+81,81,z+78)],"7caac1",9)


def house():
    joinery()
    roof()


# The lane is swept with three continuous pairs of Bezier curves. Both the
# runners in the packed snow and the bootprints are offset from those cuts.
LEFT = [(1594,1042),(1613,1083,1438,1093,1442,1143),
        (1446,1196,1801,1202,1788,1260),(1777,1320,1074,1340,768,1512)]
RIGHT = [(1761,1042),(1770,1077,1636,1104,1667,1128),
         (1714,1169,2121,1190,2133,1266),(2145,1377,1969,1452,1816,1522)]


def along(t):
    return [tuple(a*(1-t)+b*t for a,b in zip(p,q)) for p,q in zip(LEFT,RIGHT)]


def lane():
    road = LEFT+[(1816,1522),(1969,1452,2145,1377,2133,1266),
                (2121,1190,1714,1169,1667,1128),(1636,1104,1770,1077,1761,1042)]
    shape(road,down(1067,1513,"638eab","a4c6ce","76a8c3","4983a7","326388"))
    with local(clip=road):
        for _ in range(2400):
            x,y = u(840,2142),u(1057,H)
            length = u(1,58)*(y-820)/602
            line(x,y,x+length,y+u(-1.2,1.7),pick(["e1ece0","5494ad","20486d"]),
                 u(.48,2.36),u(11,77))
        for t in (.14,.244,.77,.811,.86):
            draw(along(t),"28577a",8.5,49)
            draw(along(t+.015),"bcdfdd",4,52)
    for t,width,k,a in [(-.15,7,"82b3c5",117),(-.067,21,"4e86a5",127),
                        (-.023,16,"b6d4de",146),(.012,4,"336181",136),
                        (1.02,14,"35658e",136),(1.07,12,"add0d8",116),
                        (1.14,6,"749fb6",67),(1.25,4,"7eb8ca",121)]:
        draw(along(t),k,width,a)
    # One wandering pair of footprints. Rendered as dents with a raised lip.
    route = along(.46)
    a = np.array(route[0],float)
    n = 0
    for index,segment in enumerate(route[1:]):
        b,d,e = np.array(segment,float).reshape(3,2)
        prev = a
        for t in np.linspace(.005,1,260):
            t0 = 1-t
            p = a*t0**3 + b*3*t0*t0*t + d*3*t0*t*t + e*t**3
            scale = .44+1.07*(p[1]-1050)/433
            if np.linalg.norm(p-prev)<36*scale:
                continue
            angle = np.arctan2(p[1]-prev[1],p[0]-prev[0])
            prev=p
            n+=1
            if p[1]<1074 or p[1]>1495:
                continue
            side = 6.6*(-1)**n*scale
            xx = p[0]-side*sin(angle)
            yy = p[1]+side*cos(angle)*.71
            with local(xx,yy,scale,.63*scale):
                with local(angle=angle*180/pi + (-1)**n*9 + u(-5,5)):
                    for x,w in [(-6,2.6),(2,5.9)]:
                        oval(x,1.55,w+1.26,4.31,"d3e2e1",154)
                        oval(x,0,w,3.68,"113c60",152)
                        oval(x,1,w*.81,2.88,"326288",122)
        a=e


def snowlight():
    # Warm windows cast foreshortened pools of light into the blue shadows.
    for x,y,w,h,k,a in [(1692,1076,379,90,"ffac45",165),(1911,1082,191,71,"ffb14e",129),
                         (2139,1068,268,86,"ffb052",153),(1420,1107,204,108,"ffba6a",102),
                         (1365,1197,275,90,"ffc278",139),(2280,1151,212,92,"ffbb60",129),
                         (1880,1263,316,64,"abd8dc",94)]:
        halo(x,y,w,h,k,a)
    for x in (70,211,254,392):
        xx,yy = view(x,614,-14)
        w = 55 if x in (70,392) else 25
        dx = -189 if x<200 else -117
        Y = yy+(88 if x in (70,392) else 133)
        shape([(xx-w,yy),(xx+w,yy),(xx+dx+w*1.3,Y-6),(xx+dx-1.68*w,Y)],
              down(yy,Y,("ffb851",224),("fee197",154),("ffd37e",0)))
        if x in (70,392):
            line(xx,yy,xx+dx,Y,down(yy,Y,("774730",124),("183e56",0)),6.4)
    for z in (58,171,280,390,504):
        a,b = view(460,615,z)
        shape([(a-28,b),(a+28,b-4),(a+246,b+49),(a+181,b+51)],
              down(b,b+56,("ffe197",197),("ffd88b",0)))
    halo(1662,1108,141,43,"ffe492",148)
    halo(1616,1111,156,45,"ffbf52",110)


def snowfield():
    crest = [(0,853),(414,866,525,936,720,956),(784,963,893,943,975,971),
             (1148,1029,1235,986,1321,1003),(1441,1022,1563,992,1670,999),
             (1920,1016,2175,1039,2312,994),(2439,951,2568,977,2630,962)]
    field = crest+[(W,H),(0,H)]
    shape(field,down(967,1500,"5d91b3","6b9bb8","3b7098","173b62"))
    draw(crest,"9ac2d4",6)
    with local(clip=field):
        for x,y,w,h in [(1250,1022,380,33),(1647,1173,781,174),(2110,1091,553,96),
                        (913,1284,334,121),(2228,1389,597,148)]:
            halo(x,y,w,h,"9aced6",146)
        for x,y,w,h in [(96,971,1635,127),(1117,1103,297,48),(2477,1045,613,64),
                        (2160,1287,337,89),(1297,1376,450,106)]:
            halo(x,y,w,h,"173d60",131)
        # The tree line casts tapered shadows.
        for n in range(138):
            x = u(31,2572)
            if 1417<x<2224:
                continue
            y = u(957,1058)
            d = (-1 if x<1600 else 1)*u(21,391)
            h = u(19,104)
            shape([(x,y),(x+u(8,106),y),(x+d+57,y+h),(x+d-16,y+h)],"103a65",u(11,61))
        for j in range(4685):
            x,y = u(499,2600),u(955,H)
            w = u(.7,84)*(y-680)/780
            line(x,y,x+w,y+u(-1,1),pick(["c2dee1","4191b1","1d4a70","89c4d8"]),
                 u(.47,2.45),u(11,93))
        for slopes in [
            [(689,1109),(957,1107,1037,1038,1211,1044),(1142,1063,898,1134,737,1160)],
            [(1692,1268),(1502,1241,1174,1153,976,1228),(1211,1190,1495,1293,1692,1268)],
            [(2193,1374),(2282,1227,2438,1324,2650,1164),(2584,1510),(2307,1530)],
            [(2029,1133),(2221,1085,2369,1097,2599,1030),(2599,1063),(2255,1113)],
            [(526,1348),(811,1219,993,1367,1414,1287),(1024,1418,645,1312,526,1448)]]:
            shape(slopes,"153959",87)
            draw(slopes[:2],"c0dfe5",5,97)
    lane()
    snowlight()
    for _ in range(413):
        x,y = u(986,2361),u(1015,1489)
        if chance()<.87:
            line(x,y,x+u(.3,5),y-.33,SNOW,u(.62,1.87),u(38,221))
        else:
            point(x,y,u(1.96,8.54),CREAM,u(65,193))


def lamp(x,y,s):
    with local(x,y,s):
        halo(-36,-6,166,41,"ffd478",147)
        shape([(-16,3),(15,5),(101,80),(68,81)],"10314d",127)
        for yy,w,h in [(-32,31,32),(-77,23,48),(-86,26,10),(-154,15,70),(-228,11,79)]:
            box(-w/2,yy,w,h,grad(-w*.5,0,w*.5,0,"060f1f","1a2631","956541","192331","132337"))
            line(-w*.5-1,yy,w*.5+1,yy,"111f2b",5)
            line(-w*.5-1,yy-1,w*.5+1,yy-1,"c58b50",1.94)
        for d in (-1,1):
            with local(0,-174,d,1):
                draw([(4,52),(4,25,44,46,36,19),(33,4,17,9,21,22),(23,26,30,25,29,19)],
                     "132337",4.22)
                draw([(4,16),(12,11,16,-2,31,-2),(43,-2,45,16,59,14)],"122436",4.51)
                dot(62,14,4.33,"142334")
                line(4,3,44,3,"1c1f29",6.2)
                line(8,0,46,0,"c4d1ca",3.6)
                dot(52,3,3.2,GOLD)
        halo(0,-260,212,212,"ff973b",87)
        halo(0,-260,110,131,"ffb242",137)
        halo(0,-260,66,75,"ffd066",191)
        shape([(-31,-287),(31,-287),(19,-232),(-19,-232)],down(-287,-232,"ff9e30","fffbd1","ffd571"))
        for i in (-1,1):
            line(31*i,-287,19*i,-232,"512a20",4.8)
            line(14*i,-287,8*i,-232,"7c431f",3.2)
            line(13*i,-287,7*i,-232,"ffc345",1.5)
        shape([(-27,-232),(27,-232),(13,-221),(8,-215),(-8,-215),(-13,-221)],"392830")
        line(-25,-230,25,-230,GOLD,2.3)
        shape([(-39,-286),(-25,-296,-8,-302,-6,-314),(6,-314),(10,-301,34,-297,39,-286)],"1a2432")
        draw([(-36,-291),(-23,-302,-3,-297,0,-312),(8,-307,24,-305,34,-291)],"bbd4d5",9.3)
        line(-37,-285,37,-285,"712e1f",4.5)
        line(-36,-282,36,-282,"ffcf5b",2.41)
        dot(0,-316,6.5,"172131")
        dot(-1,-319,3.77,"b4d5dc")
        halo(0,-257,36,41,"fff8b7",156)
        dot(0,-257,8.5,"fffee7")
        point(0,-257,38,"fff7b7",211)
        oval(0,0,29,7,"8db4c3")
        line(-21,-4,17,-4,"ffdf93",4.3)
        for j in range(32):
            X,Y = u(-61,61),u(-325,-186)
            dot(X,Y,u(.62,2.46),CREAM,u(47,217))


def fence(nodes):
    for x,y,s in nodes:
        shape([(x-9*s,y),(x+8*s,y-3),(x-95*s,y+31*s),(x-146*s,y+33*s)],INK,77)
    for (x,y,a),(X,Y,b) in zip(nodes,nodes[1:]):
        w = X-x
        for ht in [29,63]:
            lo,hi = y-a*ht,Y-b*ht
            shape([(x,lo),(X,hi),(X,hi+b*14),(x,lo+a*14)],"15283c")
            line(x,lo+a*3,X,hi+b*3,"644239",a*2.4)
            line(x,lo,X,hi,"84aec2",a*5.78)
            line(x,lo-a*2,X,hi-b*2,"c1d6d7",a*2,168)
            for _ in range(39):
                t = u(0,.86)
                d = u(.01,.14)
                xx,yy = x+w*t,lo+(hi-lo)*t
                line(xx,yy,xx+w*d,yy+(hi-lo)*d,pick(["abc9d1","8aaec2"]),u(.7,6.5)*a,172)
    for x,y,s in nodes:
        with local(x,y,s):
            timber(-9,-83,18,84,"41302e","8e6347")
            box(-11,-87,22,7,"112235")
            shape([(-10,-84),(-10,-101,4,-96,9,-94),(22,-85,13,-76,9,-82),(-6,-82)],"afcbd3")
            dot(-2,-57,2,"9d805d")
            oval(0,0,18,4,"5f90ae")


def bush(x,y,s,frost,accent):
    with local(x,y,s):
        halo(-18,3,132,17,"13304d",138)
        for x in range(-65,68,6):
            y = u(-16,-4)
            oval(x,y,u(9,18),u(5,10),"19384a",206)
        for j in range(37):
            xx = u(-70,70)
            end,h = xx+u(-27,27),u(14,56)*(1.16-abs(xx)/126)
            mid = (xx+end)*.5+u(-12,12)
            k = pick(["19334b","213147","142536"])
            draw([(xx,0),(mid,-h*.6,end,-h)],k,u(.87,2.45))
            for _ in range(3):
                d = pick([-1,1])
                t = u(.23,.86)
                X = xx+(end-xx)*t
                shape([(X,-h*t),(X+d*u(0,3),-h*t-8,X+d*u(8,16),-h*t-10),
                       (X+d*u(4,13),-h*t-3,X,-h*t)],k)
            if chance()<.31:
                dot(end,-h,u(.96,2.63),accent)
            if chance()<.42:
                line(mid,-h*.66,end,-h,frost,u(1.4,4),158)
        for j in range(22):
            xx = u(-84,85)
            yy = u(-20,5)
            oval(xx,yy,u(3.77,21),u(2,5),"254a68",219)
            oval(xx,yy-2,u(4,14),u(1,4.3),frost,208)


def foreground():
    # Snow drifts curl around the foundations.
    for x,y,w,h in [(1511,1066,106,23),(1811,1069,75,16),(1922,1085,123,25),
                    (2029,1066,63,8),(2207,1047,102,22)]:
        shape([(x-w,y),(x-w*.78,y-.68*h,x-w*.27,y-h,x,y-h),
               (x+w*.52,y-h,x+w*.7,y-.56*h,x+w,y),(x+w,y+h),(x-w,y+h)],
              down(y-h,y+h,"bacfcb",("628aaa",154),("6896ad",0)))
        draw([(x-w,y),(x-w*.51,y-h*1.31,x+w*.6,y-.94*h,x+w,y)],
             "ffdc9e",3.6,198)
    for x,y,s in [(1443,1077,.94),(1539,1077,.69),(1874,1084,.71),
                  (1948,1087,.86),(2181,1058,.77),(2273,1071,1.2)]:
        bush(x,y,s,"749fb3","cf582f")
    # Low firs and rails frame the bend of the lane.
    for x,y,h,w in [(2299,1149,386,95),(2406,1150,562,151),(1081,1164,487,101),
                    (1181,1147,249,64)]:
        spruce(x,y,h,w,"0b1f34","234e6e",107)
    lamp(2282,1152,.645)
    fence([(2237,1157,.71),(2311,1186,.86),(2470,1279,1.28),(2619,1407,1.97)])
    fence([(424,1495,2.17),(756,1366,1.67),(992,1277,1.26),(1167,1221,1.01),(1288,1193,.82)])
    lamp(1352,1193,.88)
    for x,y,s in [(1257,1208,1.33),(1405,1208,.8),(1097,1261,1.23),(2366,1266,2.2),
                  (2403,1322,2.39),(2303,1214,1.42)]:
        bush(x,y,s,"457ea1","be4832")
    for x,y,h,w in [(856,1467,886,196),(695,1453,1232,231),
                    (135,1634,1651,458),(478,1730,1252,396)]:
        spruce(x,y,h,w,"071831","123552",49)
    # Dark outer trees like the edges of the print block.
    for x,y,h,w in [(2621,1550,1518,310),(2533,1651,1177,287),(2390,1648,673,201),
                    (985,1636,629,191),(821,1640,825,258)]:
        spruce(x,y,h,w,"05142b","143653",64)
    for x,y,s in [(1008,1517,2.15),(2340,1510,2.7),(2468,1526,3.14)]:
        bush(x,y,s,"1f4462","a34834")


def dusk():
    # Warm spill into the air. Larger lights have colour at their edges.
    for x,y,r,a in [(1699,603,134,53),(1711,999,305,61),(1543,946,145,38),
                    (1810,779,224,33),(2105,932,181,49),(1980,650,161,29)]:
        halo(x,y,r,r,"ff9936",a)
    # Quiet values behind the site's title and navigation.
    box(0,0,1354,H,grad(0,0,1354,0,("051329",207),("08172d",190),("071931",151),("061831",0)))
    box(0,0,W,351,down(0,351,("040e23",139),("06132b",62),("051830",0)))
    box(0,1196,W,318,down(1196,1514,("081931",0),("05142b",38),("051327",184)))
    box(2200,0,400,H,grad(2200,0,2600,0,("08192c",0),("07142a",149)))


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--proof",action="store_true")
    args.add_argument("--png",action="store_true")
    cfg = args.parse_args()
    HERE.mkdir(exist_ok=True)
    start(.5 if cfg.proof else 1.5)
    sky()
    alps()
    woods()
    snowfield()
    house()
    foreground()
    dusk()
    finish(cfg.proof,cfg.png)


if __name__=="__main__":
    main()
