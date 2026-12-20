"""Saar nocturne. An invented valley, drawn for What Follows.
Requires skia-python, numpy, pillow. No external art is read.
"""
import math, random, sys, os
from math import sin,cos,pi,exp
from pathlib import Path
import skia as K, numpy as np
from PIL import Image
R=random.Random(99827)
rn=R.uniform
choice=R.choice
W,H=1800,1080
SS=float(sys.argv[1]) if len(sys.argv)>1 else 1.5
out=Path('images')
out.mkdir(exist_ok=True)
def surface():
    global s,c
    s=K.Surface(round(W*SS),round(H*SS))
    c=s.getCanvas()
    c.clear(0);c.scale(SS,SS)
def rgba(hex,alpha=255):
    return (max(0,min(int(alpha),255))<<24)|int(hex,16)
def paint(col,a=255,w=0):
    p=K.Paint(AntiAlias=True)
    if isinstance(col,str):p.setColor(rgba(col,a))
    else:p.setShader(col);p.setAlphaf(a/255)
    if w:p.setStyle(K.Paint.kStroke_Style);p.setStrokeWidth(w);p.setStrokeCap(K.Paint.kRound_Cap)
    return p
def grad(start,end,*cols):
    return K.GradientShader.MakeLinear([start,end], [rgba(*x) if isinstance(x,tuple) else rgba(x) for x in cols])
def radial(x,y,r,*cols):
    return K.GradientShader.MakeRadial((x,y),r,[rgba(*x) if isinstance(x,tuple) else rgba(x) for x in cols])
def rect(x,y,w,h,k,a=255):
    c.drawRect(K.Rect.MakeXYWH(float(x),float(y),float(w),float(h)),paint(k,a))
def glow(x,y,r,k,a):
    circle(x,y,r,radial(x,y,r,(k,a),(k,a*.35),(k,0)))
def circle(x,y,r,k,a=255,w=0):
    c.drawCircle(x,y,r,paint(k,a,w))
def line(x,y,xe,ye,k,w=1,a=255):
    c.drawLine(float(x),float(y),float(xe),float(ye),paint(k,a,w))
def path(pts,closed=True):
    p=K.Path();p.moveTo(*pts[0])
    for e in pts[1:]:
        if len(e)==2:p.lineTo(*e)
        if len(e)==4:p.quadTo(*e)
        if len(e)==6:p.cubicTo(*e)
    if closed:p.close()
    return p
def poly(pts,k,a=255,w=0,closed=True):
    c.drawPath(path(pts,closed),paint(k,a,w))
def curve(pts,k,w=1,a=255):poly(pts,k,a,w,False)
def texture(im,amount,seed=901):
    a=np.array(im)
    rng=np.random.default_rng(seed)
    n=rng.standard_normal(a.shape[:2],dtype='float32')*amount
    for factor,power in [(3,.28),(13,.17),(40,.12)]:
        u=rng.standard_normal((a.shape[0]//factor,a.shape[1]//factor),dtype='float32')
        n+=np.array(Image.fromarray(u).resize(im.size,Image.Resampling.BILINEAR))*amount*power
    for j,t in enumerate([.95,1,1.18]):
        a[:,:,j]=np.clip(a[:,:,j].astype('float32')+n*t,0,255).astype('uint8')
    return Image.fromarray(a)
def snap(name,amount=4):
    im=Image.fromarray(s.makeImageSnapshot().toarray(colorType=K.ColorType.kRGBA_8888_ColorType))
    im=texture(im,amount)
    im.save(out/(name+'.webp'),quality=89,method=5)
    return im

def sky():
    rect(0,0,W,H,grad((0,0),(0,620),'07142f','102c50','245577','63969e','deb180'))
    glow(1370,365,690,'99cfd3',40)
    # Fine stars in wandering clusters
    for n in range(1280):
        x=rn(0,W);y=rn(0,575)
        alpha=rn(30,190)*min(1,(600-y)/250)
        circle(x,y,rn(.19,.93),choice(['a6cedd','f4efc8','ffffff']),alpha)
    for n in range(46):
        x=rn(0,W);y=rn(0,445)
        r=rn(1,2)
        glow(x,y,10*r,'afd6eb',72)
        circle(x,y,r,'fff1c4',225)
        if n%3==0:
            for dx,dy in [(r*2.6,0),(0,r*4.3)]:
                line(x-dx,y-dy,x+dx,y+dy,'fff5d9',.68,175)
    # the moon and an engraved halo
    x,y,r=1332,246,97
    glow(x,y,385,'ffe3a3',68)
    glow(x,y,181,'fff0b5',74)
    for j in [1.06,1.18,1.33,1.56,1.84]:
        circle(x,y,r*j,'ffedbd',62/j,.65)
    circle(x,y,r,grad((x,y-r),(x,y+r),'fff8d9','fff2bd','ffd286'))
    c.save();c.clipPath(K.Path().addCircle(x,y,r))
    for _ in range(800):
        xx=x+rn(-r,r); yy=y+rn(-r,r)
        rect(xx,yy,rn(1,8),rn(.4,1.3),'cd854c',rn(3,18))
    for j in range(15):
        yy=y+55+j*3.55
        line(x-r,yy,x+r,yy,'fff7ca',.67,116)
    c.restore()
    # Long linocut cloud shapes
    def cloud(x,y,w,h,color,opacity):
        points=[(x,y)]
        m=16
        levels=[0]+[sin(pi*j/m)*rn(.1,1.05)*h for j in range(1,m)]+[0]
        for j in range(1,m+1):
            x1=x+(j-1)*w/m
            points.append((x1+w/m*.8,y-levels[j-1],x1+w/m*.35,y-levels[j],x1+w/m,y-levels[j]))
        points.append((x+w*.4,y+h*.08))
        poly(points,color,opacity)
        for j in range(12):
            xx=x+rn(-.15,.8)*w; yy=y+rn(0,.2)*h
            line(xx,yy,xx+rn(.08,.27)*w,yy,color,rn(.45,1.5),rn(.3,1)*opacity)
    for v in [(1340,289,521,27,'f8c998',137),(941,344,384,17,'ffe3ac',155),
              (1170,368,553,26,'d2d5b6',104),(750,423,480,21,'ecc796',88),
              (37,313,554,29,'75a9b4',36),(-169,282,574,14,'79b4c8',28),
              (1581,174,260,10,'9ccbd0',85),(884,238,227,12,'99bfca',43),
              (1053,405,416,9,'f8d4ac',123)]:
        cloud(*v)
    for x,y,k in [(1128,285,1.06),(1098,301,.81),(1062,298,.55),(1035,316,.43),(1010,319,.42)]:
        poly([(x-13*k,y-4*k),(x-6*k,y-4*k,x,y),(x+3*k,y-6*k,x+13*k,y-9*k),
              (x+6*k,y-5*k,x+.8*k,y+3*k),(x-4*k,y-.5*k,x-13*k,y-4*k)],'0b2642',206)
    # one streak
    line(729,187,900,116,grad((729,187),(900,116),('fdf6d3',170),('d6f2f7',0)),1.15)
    circle(729,187,1.3,'fcf6cc')
def pine(x,y,h,k,sp=1):
    w=h*rn(.13,.235)*sp
    pts=[(x,y-h)]
    for j in range(1,9):
        f=j/9;pts.extend([(x-f*w*rn(.65,1.16),y-h*(1-f)),(x-f*w*rn(.12,.72),y-h*(1-f+.04))])
    pts.extend([(x-w*.1,y-h*.14),(x,y),(x+w*.1,y-h*.14)])
    for j in range(8,0,-1):
        f=j/9;pts.extend([(x+f*w*rn(.12,.72),y-h*(1-f+.04)),(x+f*w*rn(.65,1.16),y-h*(1-f))])
    poly(pts,k)
def ridge(nodes,shade,tree,treeheight,rough=4,glowcol=None):
    # Hermite-like curve between control points
    grid=np.arange(-6,W+7,2)
    xs,ys=zip(*nodes)
    yvals=np.interp(grid,xs,ys)
    for _ in range(3):yvals=np.convolve(np.pad(yvals,(12,12),mode='edge'),np.ones(25)/25,mode='valid')
    for l,amp in [(6,.25),(24,.45),(88,1.0),(196,1.8)]:
        xn=np.arange(-6,W+10+l,l); yvals+=np.interp(grid,xn,[rn(-rough,rough)*amp for q in xn])
    pts=list(zip(grid,yvals))
    poly(pts+[(W,H),(0,H)],shade)
    if glowcol:curve(pts,glowcol,2,100)
    if treeheight:
        for x,y in pts:
            if rn(0,1)<.61:
                h=rn(.17,1.19)*treeheight
                if h<13:poly([(x-h*.28,y+3),(x,y-h),(x+h*.4,y+3)],tree)
                else:pine(x,y+7,h,tree)
    return lambda x:float(np.interp(x,grid,yvals))
def hills():
    ridge([(0,343),(356,395),(670,345),(840,393),(1104,439),(1313,389),(1550,445),(1800,335)],'608da2','608da2',0,8,'98b4b5')
    ridge([(0,359),(282,409),(652,427),(882,392),(1142,501),(1412,432),(1634,474),(1800,360)],'397793','397793',6,6)
    ridge([(0,482),(407,416),(640,471),(885,469),(1055,516),(1320,475),(1642,534),(1800,416)],'2d617e','2d617e',14,5)
    for n in range(92):
        x=rn(610,1760);y=rn(471,609)
        line(x,y,x+rn(4,168),y,'9fc0be',rn(.4,2.3),rn(4,52))
    ridge([(0,495),(603,500),(847,536),(1063,548),(1154,566),(1290,515),(1577,442),(1800,319)],'1d4967','1d4967',23,5)
    ridge([(0,293),(254,378),(566,469),(862,528),(1072,590),(1293,563),(1577,527),(1800,462)],'143250','143250',18,5)
    for n in range(375):
        x=rn(815,1660);y=rn(533,590)-max(0,x-1040)*.108
        if x<1100 or y<564:rect(x,y,rn(.9,3.25),rn(.9,1.9),choice(['eac780','fcf0c6','e2a961']),rn(60,210))
    rect(0,466,W,136,grad((0,466),(0,602),('6a9ca0',0),('5c979d',113)))
    # The bank and forest on the left surround the letters
    ridge([(0,215),(252,349),(496,503),(614,498),(735,555),(955,611),(1125,625),(1810,615)],'0c2441','0c2441',31,7)
    rect(0,0,1130,738,grad((0,0),(1130,0),('071934',175),('0b1d38',111),('091932',0)))
def river():
    rect(0,596,W,490,grad((0,596),(0,H),'7da8a7','235370','0d345a','0b223c'))
    for n in range(7600):
        y=rn(596,H); f=(y-596)/490
        x=rn(0,W);w=rn(1,54)*(.18+1.5*f)
        k=choice(['85bac2','87bcca','103959','0a2a45','295574'])
        line(x,y,x+w,y+rn(-.4,.4),k,rn(.25,2.1),rn(12,108))
    # Broken moon path, widening in the foreground
    for n in range(1900):
        y=rn(596,H);f=(y-596)/484
        x=R.gauss(1240+112*sin(f*2.45)-112,(.18+f)*112)
        w=rn(2,35)*(.27+f*1.4)
        line(x,y,x+w,y,choice(['a8c5be','ffd690','ffedbd','87c6c9','628fa2']),
             rn(.48,2.2),rn(35,198)*(1.16-f*.6))
    poly([(0,455),(523,482),(731,531,975,589,1058,596),(892,612,940,625,1066,636),(1070,648,846,671,768,680),
          (604,714,502,828,220,913),(0,955)],'102940')
    for n in range(200):
        x=rn(740,986);y=rn(636,645)
        line(x,y,x+rn(2,94),y,'89b6ad',.8,rn(16,85))
    state=R.getstate()
    for n in range(1400):
        x=rn(314,1044)
        y=502+min(1,(x-314)/717)*94
        y+=sin((x-325)/729*pi)*25+rn(-12,16)
        h=rn(4,66)*(1.12-min(1,(x-314)/730))
        pine(x,y,h+6,choice(['0c233c','0f2842','0f2b44']))
    for n in range(650):
        x=rn(558,1040)
        y=640+(max(0,971-x)/394)**1.45*112
        pine(x,y+15,rn(5,66)*(.31+max(0,1040-x)/421),'0b233b')
    R.setstate(state)
    poly([(1802,540),(1154,568),(1082,585,1036,588,1006,595),(1230,610,1250,615,1231,619),
          (1277,628,1287,644,1177,668),(1433,719,1482,818,1802,865)],'17354a')
    for n in range(560):
        x=rn(971,1800);y=rn(680,1038)
        line(x,y,x+rn(1,9),y,'cacdba',.83,rn(30,124))
def house(x,y,d,kind=0):
    w=rn(14,29)*d;h=rn(14,39)*d
    t=w*rn(.36,.86);k=choice(['35657d','527a83','749393','a39a83','c89e69','976655','7d6d64','e7bf83'])
    a=w*rn(.2,.35)
    rect(x-w/2,y-h,w,h,k)
    rect(x+w/2-a,y-h,a,h,'143753',167)
    poly([(x-w/2,y-h),(x-a*.38,y-h-t),(x+w/2-a,y-h)],k)
    poly([(x-a*.38,y-h-t),(x+w/2-a,y-h),(x+w/2+d,y-h+.4*d),(x+a*.6,y-h-t)],choice(['0c223d','543f47','62363a','16334b']))
    line(x-w/2-d,y-h+.4*d,x-a*.38,y-h-t,'102b43',1.31*d)
    line(x-w/2,y-h-.4*d,x-a*.38,y-h-t,'e3ae66',.67*d,201)
    if rn(0,1)<.32:rect(x+w*.26,y-h-t,w*.085,t*.59,'0b213b')
    if d>.8:line(x-w/2,y,x-w/2,y-h,'e4b474',.8*d)
    for r in range(1,max(2,int(h/7.1/d))):
        for col in range(3):
            xx=x-w*.39+col*w*.238;yy=y-h+(r-.44)*7.1*d
            rect(xx-d*.37,yy-d*.32,3.27*d,4.22*d,'0b2339')
            if rn(0,1)<.69:
                rect(xx,yy,2.36*d,3.17*d,choice(['ffc261','ffe693','ffdca2']))
                if d>1:line(xx+1.2*d,yy,xx+1.2*d,yy+3*d,'995639',.47*d,195)
    rect(x-w*.25,y-d*5.4,d*4.2,d*5.4,'0d273f')
def church(x,y,sc):
    c.save();c.translate(x,y);c.scale(sc,sc)
    rect(-24,-48,109,48,'99715e')
    poly([(-19,-47),(13,-86),(69,-86),(95,-47)],'19273d')
    poly([(12,-86),(69,-86),(95,-47),(84,-47)],'6d4c48')
    for xx in [19,32,45,58,71]:
        rect(xx,-36,6,25,'283848');circle(xx+3,-36,3,'27394b')
        rect(xx+1,-35,3.9,22,'ffce73')
        line(xx+3,-35,xx+3,-13,'714f4c',.8)
        rect(xx+9,-44,2,44,'e0b779',145)
    rect(-19,-110,39,110,'b18c64')
    rect(-19,-110,21,110,'d0b27d')
    rect(4,-110,16,110,'584f4b')
    for yy in [-100,-93,-74,-47,-45,-7]:
        rect(-22,yy,44,2.4,'263c4c');line(-22,yy,3,yy,'efca83',1.24)
    for xx in [-16,-10,-4,7,12]:
        rect(xx,-88,3,12,'132d43')
    for xx in [-9,11]:
        circle(xx,-60,7,'132d43');circle(xx,-60,5.4,'ffdc82')
        line(xx,-60,xx,-64,'462e39',1);line(xx,-60,xx+3,-59,'462e39',1)
    rect(-13,-33,7,14,'684743');rect(-12,-32,5,11,'fbd275')
    poly([(-25,-101),(-16,-118),(-11,-130),(-7,-137),(0,-186),(7,-137),(12,-130),(19,-115),(25,-101)],'0c243d')
    poly([(-25,-101),(-16,-118),(-11,-130),(-7,-137),(0,-186),(-2,-132),(-10,-101)],'457280')
    line(-24,-101,-13,-125,'fbd27e',1.1)
    line(0,-182,0,-201,'121f34',1.4);circle(0,-186,2.33,'ffcf73')
    line(-4,-197,4,-197,'1a3045',1.7)
    c.restore()
def town():
    # Dark land and poplars hold the roofs against the hillside
    poly([(1040,591),(1150,570),(1322,558),(1544,547),(1800,477),(1800,816),
          (1380,727),(1186,662),(1263,621)],'183650')
    for n in range(490):
        x=rn(1150,1830); y=582-((x-1100)/730)**2*110+rn(-15,13)
        pine(x,y,rn(7,54),choice(['15314c','17394b','153752']))
    for i in range(135):
        x=rn(1054,1710);y=590+((x-1054)/600)**2*rn(-89,5)+rn(-4,7)
        house(x,y,rn(.13,.54))
    church(1170,594,.39)
    for n in range(137):
        x=rn(1266,1810); y=617-((x-1360)/450)**2*45+rn(0,75)
        pine(x,y,rn(21,102),choice(['0a223c','142b46','15314a']))
    for r in range(4):
        x=1204-r*16
        while x<1810:
            x+=rn(8,19)*(1+.16*r)
            y=602+((x-1203)/594)*41+r*7+rn(-7,7)
            house(x,y,rn(.53,1.08))
    church(1446,665,1.15)
    for n in range(95):
        x=rn(1494,1810); y=686+((x-1430)/450)**1.48*118+rn(-24,9)
        pine(x,y,rn(33,104),choice(['0b1e34','142c42','173348']))
    for r in range(2):
        x=1168
        while x<1810:
            d=rn(.71,1.42)*(1+max(0,x-1200)*.00084)
            x+=rn(12,24)*d
            y=653+((x-1160)/686)**1.45*143+r*12+rn(-3,2)
            if x>1196 and 1410<x<1513:d*=.52
            house(x,y,d)
    # Ochre embankment
    pts=[]
    for x in range(1140,1831,6):
        y=666+(max(0,x-1160)/686)**1.45*143
        pts.append((x,y))
    line(1128,666,1151,666,'ecc68c',1.4)
    poly(pts+[(1830,850)]+[(x,y+16) for x,y in reversed(pts)],'142a44')
    curve(pts,'ddb27c',2.1)
    curve([(x,y+6) for x,y in pts],'976957',1.5)
    for x,y in pts[3::5]:
        line(x,y,x,y+8,'82756b',1.1)
        line(x,y-15,x,y,'091d35',1.3)
        glow(x,y-14,13,'ffa451',105)
        circle(x,y-14,2.1,'ffdd85')
        # lights broken on the water
        for n in range(64):
            h=rn(.01,1)
            xx=x-h*30+R.gauss(0,3+22*h)
            yy=y+17+h*rn(76,210)
            line(xx,yy,xx+rn(2,7+h*22),yy,choice(['ffb04c','dc7d47','ffe3a0','c8855b']),rn(.4,2),(205-142*h)*rn(.4,1))
    for i in range(15):
        x=rn(1422,1495);y=rn(756,954)
        glow(x,y,15,'d69355',23)
def shade():
    rect(0,0,1090,H,grad((0,0),(1090,0),('07162d',220),('061732',158),('081833',0)))
    rect(0,0,W,169,grad((0,0),(0,169),('051127',106),('07162b',0)))
    rect(0,925,W,170,grad((0,925),(0,1095),('06182c',0),('060f24',186)))
def still():
    surface()
    sky();hills();river();town();shade()
    return snap('valley',3.8)
def viaduct():
    surface()
    # The bank narrows under the viaduct.
    poly([(0,652),(242,709),(472,812),(788,895),(977,986),(1114,1080),(0,1080)],'0a2037')
    c.save();c.translate(0,921);c.rotate(-5.4)
    k='09182c'
    rect(-40,0,2071,51,k)
    for j in range(-1,11):
        x=j*221+42; w=180; h=170
        poly([(x-22,0),(x+w+23,0),(x+w+23,430),(x+w,430),(x+w,h),
             (x+w,h-146,x,h-146,x,h),(x,430),(x-22,430)],k)
        curve([(x-2,482),(x-2,h),(x-2,h-150,x+w+2,h-150,x+w+2,h),(x+w+2,481)],'1f4057',6)
        curve([(x-7,477),(x-7,h),(x-7,h-161,x+w+7,h-161,x+w+7,h),(x+w+7,477)],'376277',1)
        for axis in [x-4,x+w+4]:
            rect(axis-6,h+1,11,2.8,'2a4a60');rect(axis-5,h-1,10,2,'375b67')
        for i in range(1,16):
            a=i/16*pi
            xx=x+w*.5
            line(xx-cos(a)*94,h-sin(a)*114,xx-cos(a)*101,h-sin(a)*123,'1e3b54',1.12)
        for i in range(27):
            xx=x+rn(-20,w+20);y=rn(9,46)
            line(xx,y,xx+rn(3,22),y,'365f6b',rn(.4,1.3),rn(24,127))
        rect(x-30,17,18,30,'0e2339');rect(x-31,20,21,5,'213344')
    rect(-50,0,2050,10,'2c445d');rect(-50,3,2050,1,'7b7266')
    rect(-50,12,2050,1.7,'b38354',145)
    rect(-50,24,2050,2.4,'213548')
    rect(-50,-4,2050,5,'07172a')
    c.restore()
    return snap('bridge',2.2)
def carriage(x,d=1):
    c.save();c.translate(x,0);c.scale(d,d)
    color='703c3b'
    for axle in [17,34,170,187]:
        circle(axle,-8,8,'030e20');circle(axle,-8,3.9,'293345')
    rect(-8,-17,220,5,'080e1f')
    rect(1,-52,202,36,color)
    rect(0,-56,203,2,'ce8750')
    rect(0,-51,204,2,'d69451')
    rect(1,-47,202,20,'14243b')
    rect(1,-29,202,1.8,'ffc169')
    rect(1,-23,202,1,'b7835d')
    poly([(-1,-52),(0,-64,11,-63),(193,-63),(203,-63,205,-52)],'102039')
    line(5,-61,197,-61,'517487',1.4)
    for xx in [3,190]:
        rect(xx,-49,11,31,'302638');rect(xx+2,-45,7,12,'bc7048')
    for i in range(10):
        xx=19+17*i
        rect(xx-1,-46,15,15,'b68c61')
        rect(xx,-45,13,13,grad((xx,-45),(xx,-31),'fff3ab',choice(['d3793f','f1a345','d98953'])))
        if rn(0,1)<.4:
            circle(xx+7,-38,2.4,'563b3b');rect(xx+4,-36,6,4,'533439')
        if rn(0,1)<.25:rect(xx,-45,13,rn(3,10),'763f38',148)
        line(xx+6.5,-44,xx+6.5,-31,'915742',.74)
        glow(xx+6,-39,19,'ffb158',60)
    c.restore()
def express():
    surface();c.save();c.translate(0,919);c.rotate(-5.4)
    for j in range(5):
        carriage(1030-209*j)
    c.translate(1244,0)
    rect(-7,-18,38,5,'070f21')
    # Rounded electric locomotive with a brass waistline
    for x in (19,39,142,162):
        circle(x,-11,10,'061125');circle(x,-11,6,'263949')
    poly([(0,-16),(0,-50),(2,-65,12,-65),(115,-65),(155,-65,173,-42),(185,-25),(185,-16)],'101c31')
    poly([(6,-26),(6,-51),(11,-61,28,-61),(122,-61),(150,-61,170,-42),(181,-25)],'803e36')
    rect(5,-48,136,18,'182c40')
    for xx in [11,24,96,110,124]:
        rect(xx,-47,10,14,'f8ba62')
    for xx in range(43,94,5):
        line(xx,-49,xx,-31,'80583f',1.65)
    for j in range(4):rect(13,-28+j*2,157,1.23,'e69952',220)
    line(9,-57,142,-57,'ffc56b',2.2)
    poly([(146,-51),(155,-51),(170,-39),(154,-39)],'ffe28a')
    line(75,-65,53,-78,'0c1b30',2);line(53,-78,74,-90,'0c1b30',2)
    line(59,-90,88,-90,'13263a',1.8)
    poly([(175,-36),(401,-99),(401,-10)],grad((179,-35),(400,-32),('ffd691',76),('fdf6d3',0)))
    glow(177,-36,45,'ffb250',147);circle(177,-36,4.5,'fff4ba')
    c.restore()
    return snap('express',2.3)
def foreground():
    surface();c.save();c.translate(0,920);c.rotate(-5.4)
    for x in range(-52,2050,13):
        line(x,-13,x,2,'0d1b2c',1.12)
    rect(-50,-14,2100,1.6,'112536');rect(-50,-2,2100,2,'1b2938')
    for j in range(9):
        x=j*273+58
        rect(x,-112,2,113,'0a1527');rect(x-3,-13,8,14,'0b1631')
        poly([(x-1,-112),(x+21,-112),(x+1,-96)],'081726')
        glow(x+19,-109,22,'ffa355',98)
        circle(x+19,-109,2.5,'ffcc71')
        curve([(x,-107),(x+132,-85,x+273,-107)],'12233a',.73)
    c.restore()
    # Riverbank silhouettes in the near field
    for n in range(181):
        x=rn(-20,1880)
        if 555<x<1295:continue
        y=1110;h=rn(60,175)+((max(0,abs(x-924)-315)/565)**2)*314
        if x>1300:h*=.79
        pine(x,y,h,choice(['081832','0a2039','0a1c30']),1.4)
    for n in range(89):
        x=rn(-20,1880)
        if 348<x<1490:continue
        y=1140;h=rn(92,216)+((max(0,abs(x-933)-430)/552)**1.6)*440
        pine(x,y,h,'061327',1.32)
    for x,y,h in [(69,1180,596),(1710,1140,464),(1788,1137,618),(1924,1290,773)]:
        pine(x,y,h,'061225',1.33)
    rect(0,967,W,115,grad((200,967),(200,1082),('04112b',0),('061123',124)))
    return snap('forest',2.8)
if __name__=='__main__':
    im=still()
    for layer in [viaduct(),express(),foreground()]:
        im=Image.alpha_composite(im,layer)
    im.save(out/'postcard.webp',quality=91,method=5)
    im.convert('RGB').resize((1200,720),Image.Resampling.LANCZOS).save(out/'share.jpg',quality=92,optimize=True)
    im.thumbnail((1380,828));im.save('valley-draft.png')
