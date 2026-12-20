"""Saar at night. Original procedural illustration. No network, fonts, or assets.
Created with Python 3.12, resvg-py 0.5.0, Pillow 11.3.0 and NumPy 2.1.1.
Recreate the local dependencies on a new system with
    python -m pip install resvg-py==0.5.0 Pillow==11.3.0 numpy==2.1.1
For PNG proofs or all delivery files run one of
    python saar_night.py --preview
    python saar_night.py
Use --svg to retain the editable untextured intermediate on either run.
The river and cabin layers have matching dimensions and share their origin.
Draw the cabin above the river with identical positioning for the composite.
"""
from __future__ import annotations
from pathlib import Path
from math import sin, cos, tan, pi, sqrt, radians, exp
from random import Random
import argparse
import io
HERE = Path(__file__).resolve().parent
import resvg_py
from PIL import Image
import numpy as np

W, H = 1800, 1080
defs, scene = [], []
emit = scene.append
R = Random()
U, choice = R.uniform, R.choice
DARK = "081630"
INK = "0b1c35"
HONEY = "f4bf72"
MILK = "f4e6c1"

def k(x):
    return f"{x:.2f}".rstrip("0").rstrip(".") if isinstance(x, float) else str(x)

def paint(c):
    if c is None or c == 'none':
        return 'none'
    return f'url(#{c[1:]})' if c.startswith('@') else '#' + c

def style(c, s=None, w=1, a=1):
    z = f' fill="{paint(c)}"'
    if s:
        z += f' stroke="{paint(s)}" stroke-width="{k(w)}"'
    if a < 1:
        z += f' opacity="{k(a)}"'
    return z

def grad(name, colors, direction='v', pos=None):
    data = []
    for j,c in enumerate(colors):
        o = pos[j] if pos else j/(len(colors)-1)
        if isinstance(c,tuple): c,a = c
        else: a = 1
        data.append(f'<stop offset="{o:.4f}" stop-color="#{c}" stop-opacity="{k(a)}"/>')
    if direction == 'r':
        tag,d = "radialGradient",''
    else:
        tag = "linearGradient"
        d = {'v': 'x1="0" y1="0" x2="0" y2="1"', 'h': 'x2="1" y2="0"',
             'd':'x1="0" y1="0" x2="1" y2="1"', 'u':'x1="0" y1="1" x2="1" y2="0"'}[direction]
    defs.append(f'<{tag} id="{name}" {d}>' + ''.join(data) + f'</{tag}>')
    return '@'+name

def group(t='',a=1,mask=''):
    z = f' transform="{t}"' if t else ''
    if a<1: z += f' opacity="{k(a)}"'
    if mask: z += f' clip-path="url(#{mask})"'
    emit(f'<g{z}>')

def end(): emit('</g>')

def clip(name,path):
    defs.append(f'<clipPath id="{name}"><path d="{path}"/></clipPath>')
    group(mask=name)

def p(path,c,s=None,w=1,a=1):
    emit(f'<path d="{path}"{style(c,s,w,a)}/>')

def pts(points):
    return ' '.join(f'{k(x)},{k(y)}' for x,y in points)

def poly(points,c,s=None,w=1,a=1):
    p('M'+pts(points)+'Z',c,s,w,a)

def l(path,s,w=1,a=1):
    p(path if isinstance(path,str) else 'M'+pts(path),None,s,w,a)

def ln(x1,y1,x2,y2,s,w=1,a=1):
    l(f'M{k(x1)} {k(y1)}L{k(x2)} {k(y2)}',s,w,a)

def b(x,y,w,h,c,r=0,a=1,s=None,sw=1):
    emit(f'<rect x="{k(x)}" y="{k(y)}" width="{k(w)}" height="{k(h)}" rx="{k(r)}"{style(c,s,sw,a)}/>')

def e(x,y,rx,ry,c,s=None,w=1,a=1):
    emit(f'<ellipse cx="{k(x)}" cy="{k(y)}" rx="{k(rx)}" ry="{k(ry)}"{style(c,s,w,a)}/>')

def dot(x,y,r,c,a=1):
    e(x,y,r,r,c,a=a)

def halo(x,y,rx,ry,col,a=1):
    name='lit'+col
    if name not in glows:
        grad(name,[(col,1),(col,.47),(col,.15),(col,0)],'r',[0,.25,.62,1])
        glows.add(name)
    e(x,y,rx,ry,'@'+name,a=a)
glows = set()

def sparkle(x,y,h,c=MILK,a=1):
    group(f'translate({k(x)} {k(y)}) scale({k(h/10)})',a)
    p('M0 -11 Q.6 -.8 8 0 Q.6 .6 0 11 Q-.6 .6 -8 0 Q-.6 -.8 0 -11Z',c)
    end()

def scratch(x,y,w,h,c,a=1):
    poly([(x,y),(x+w*.18,y-h*.52),(x+w,y-h*.21),(x+w*.69,y+h*.47),(x+w*.14,y+h*.23)],c,a=a)

def block(x,y,sc=1,rot=0):
    group(f'translate({k(x)} {k(y)}) rotate({k(rot)}) scale({k(sc)})')

def sky():
    R.seed(2075)
    grad('sky',['0b1c3c','16456a','44859a','8eb6af','e5c993'],'v',[0,.41,.69,.89,1])
    b(0,0,W,554,'@sky')
    halo(966,239,560,330,'7fc3c4',.48)
    for j in range(205):
        x,y=U(100,1700),U(4,364)
        if ((x-960)**2+(y-177)**2)<83**2: continue
        rad=U(.38,1.15)
        dot(x,y,rad,choice(['e3f6e6','b7e8ec','f9e4bf']),U(.32,.95))
    for x,y,h in [(441,113,5),(561,207,4),(784,146,6),(817,224,4),(1116,105,4),(1213,193,6),(1353,132,4),(621,83,3),(1443,248,5)]:
        halo(x,y,h*3,h*3,'b8ece9',.43)
        sparkle(x,y,h,'fff4d9')
    mx,my=960,177
    halo(mx,my,239,239,'efdc98',.31)
    halo(mx,my,113,113,'ffe3a5',.37)
    for radius,alpha in [(74,.24),(99,.106)]:
        e(mx,my,radius,radius,None,'f7dfae',.9,alpha)
    grad('luna',['fff3cf','ffedbd','f8cf8e'])
    dot(mx,my,62,'@luna')
    # Patches caught by the lower limb of the moon
    for j in range(44):
        angle,r=U(.16,2.97),U(43,59)
        x,y=mx+cos(angle)*r,my+sin(angle)*r
        e(x,y,U(.6,4),U(.6,2.4),'dc9255',a=U(.09,.19))
    # High horizontal cloud banks cut into broad, dry strokes
    p('M442 271 L514 267 529 261 602 260 634 252 717 250 742 244 796 244 811 235 854 236 883 225 932 226 954 223 1001 226 951 228 924 236 901 236 875 243 802 248 747 258 669 260 630 268Z','acc9b8',a=.59)
    p('M901 219 L931 216 958 218 980 213 1007 213 1020 209 1062 210 1084 214 1153 214 1126 216 1048 217 1022 222 976 223 966 221Z','b9cfb6',a=.86)
    p('M964 225 L989 227 1013 226 1018 229 1037 229 1051 231 929 235 901 239 846 239 828 243 771 243 792 239 846 235 879 228Z','e3d7a8',a=.51)
    p('M1081 262 L1114 259 1144 252 1198 252 1237 243 1314 242 1348 230 1364 232 1401 224 1445 224 1470 215 1660 211 1653 228 1516 232 1494 240 1396 242 1354 250 1280 252 1249 260Z','80b4b8',a=.56)
    for cx,cy,w in [(582,260,310),(1214,245,210),(896,242,96),(499,193,178),(981,220,71),(1400,184,148)]:
        for j in range(15):
            x,y=cx+U(-w,w),cy+U(-13,24)
            scratch(x,y,U(13,126),U(.5,2),choice(['d9d9b0','9ad2cf','ffc988']),U(.11,.58))
    # A pinprick of motion high above the valley
    p('M703 180 L798 123 762 147 703 181Z','e4f1e0',a=.5)
    dot(703,180,1.7,'fcf8d9')

def ridge(points, fill, h=3, density=3.0,base=560, edge=None):
    # Walk the line of hills with irregular jagged, wooded contours.
    out=[]
    for (x1,y1),(x2,y2) in zip(points,points[1:]):
        count=max(1,int(abs(x2-x1)/density))
        for j in range(count):
            t=j/count
            x,y=x1+(x2-x1)*t,y1+(y2-y1)*t
            out.append((x,y-U(.35,h)*(.41+.59*sin(x*.021)**2)))
    out.append(points[-1])
    poly(out+[(points[-1][0],base),(points[0][0],base)],fill)
    if edge: l(out,edge,.75,.7)
    return out

def fir(x,y,h,col,light=None):
    pts1,pts2=[],[]
    n=R.randint(5,8)
    for i in range(1,n+1):
        t=i/n*.74+.12
        w=h*t*U(.15,.23)
        pts1.extend([(x-w*.49,y-h+h*t-h*.073),(x-w,y-h+h*t)])
        pts2.extend([(x+w*.55,y-h+h*t-h*.073),(x+w*U(.86,1.21),y-h+h*t)])
    poly([(x+.012*h,y-h)]+pts1+[(x-h*.025,y-h*.17),(x-h*.025,y),(x+h*.024,y),(x+h*.02,y-h*.2)]+pts2[::-1],col)
    if light:
        for j in range(0,len(pts1),2):
            x2,y2=pts1[j+1]
            poly([(x2,y2),(x-1,y2-h*.105),(x2+h*.057,y2-h*.025)],light,a=.64)

def hilllife(points,col,size,p=1):
    for x,y in points:
        if R.random()<p:
            fir(x,y+size*.24,U(size*.25,size),col)

def hills():
    R.seed(419)
    ridge([(0,385),(493,284),(710,372),(794,351),(914,310),(969,305),(1025,299),(1135,323),(1276,291),(1432,347),(1800,350)],'6a9ca4',4,2)
    ridge([(0,259),(305,262),(411,290),(468,286),(530,275),(570,280),(602,289),(631,288),(702,322),(760,339),(808,371),(866,383),(936,401),(1005,396),(1236,439)],'4c8797',4.8,1.4)
    p('M620 287 L661 309 727 329 787 360 817 383 869 387 892 396 949 403 941 455 921 418 843 395 777 370 720 351Z','3c7889')
    ridge([(684,483),(803,447),(871,412),(959,396),(1049,364),(1123,355),(1193,324),(1262,299),(1300,297),(1350,275),(1414,262),(1472,247),(1520,242),(1667,275),(1800,269)],'3c7687',5,1.3)
    for x,y,wd in [(716,387,94),(986,456,234),(1104,371,178),(884,431,138)]:
        for j in range(9):
            scratch(x+U(-55,60),y+U(-7,12),U(19,wd),U(.7,2.2),'a1cab8',U(.21,.39))
    # Small fields interrupted by belts of conifers
    p('M1035 392 L1191 336 1300 307 1375 279 1344 315 1263 348 1293 355 1200 386Z','578e92')
    for i in range(33):
        x=1083+i*8.62
        y=377-(x-1083)*.335
        ln(x,y,x-36-i*.7,y+21,'31687c',1.2,.8)
    points=ridge([(0,163),(221,185),(277,209),(315,232),(360,244),(393,269),(436,292),(493,308),(571,339),(627,372),(698,389),(789,424),(823,430),(877,454),(915,470),(946,480),(974,486)],'25566d',7,1.4)
    hilllife(points,'25566d',12,.3)
    grad("slope",['285b6c','173950'])
    points=ridge([(932,500),(969,474),(1026,454),(1081,450),(1138,419),(1197,390),(1258,380),(1312,349),(1369,323),(1449,309),(1486,273),(1564,248),(1643,193),(1713,188),(1800,175)],'@slope',7,2.3)
    hilllife(points[38:],'245368',18,.56)
    # Folded sections of vineyard facing the moon
    vineyard='M1148 435 L1223 419 1240 392 1274 388 1333 357 1386 345 1443 329 1417 363 1375 385 1334 402 1303 420 1254 431 1226 449Z'
    p(vineyard,'366f78')
    clip('vines',vineyard)
    for j in range(55):
        x=1214+j*6.08
        l(f'M{k(x)} 318 Q{k(x-44)} 385 {k(x-150)} 467','21516a',2.5)
    for j in range(3):
        l(f'M1156 {439+j*16} Q1323 {390+j*16} 1436 {310+j*16}','648d89',1.9,.78)
    end()
    p('M1329 439 L1368 396 1439 369 1478 335 1544 309 1654 270 1708 307 1670 435 1402 458Z','1b4359')
    points=ridge([(0,234),(308,291),(351,323),(404,339),(480,381),(525,399),(610,431),(708,462),(793,477),(871,485),(917,503)],'16384f',8,2.4)
    hilllife(points,'16384f',22,.52)
    points=ridge([(1237,492),(1344,446),(1401,441),(1466,396),(1520,366),(1543,336),(1595,318),(1675,274),(1753,223),(1800,243)],'112e46',12,2.3,base=615)
    hilllife(points,'112e46',45,.4)
    # The light that lingers in the distant bend of the valley
    halo(940,468,208,91,'b9b990',.35)
    for x in range(612,1450,8):
        y=487-abs(x-921)*U(.24,.36)
        if R.random()<.43:
            for j in range(R.randint(2,5)):
                b(x+U(-10,7),y+U(-4,4),U(1,3),U(1,2.3),choice([HONEY,'ffe7ac','fdc661']),a=.94)
    for j in range(7):
        scratch(U(863,946),U(482,499),U(33,121),U(.5,1.6),'d3d1a0',.46)


def glimmer(x,y,width,depth,c=HONEY,n=22,alpha=.94):
    for _ in range(n):
        t=R.random()**1.3
        mid=x+U(-.49,.49)*width*(.47+t)
        size=U(.14,.85)*width*(.49+t*.7)
        scratch(mid-size*.5,y+t*depth,size,U(.36,2.3),c,alpha*U(.46,1)*(1-.53*t))

def river():
    R.seed(981)
    grad('water',['8eb4a6','508994','25647c','143952','112f49'],'v',[0,.15,.43,.8,1])
    grad('deepwater',['112f49','0a213b','081930'])
    b(0,494,W,264,'@water')
    b(0,750,W,330,'@deepwater')
    p('M0 523 L478 510 761 503 869 496 954 495 929 497 928 500 904 500 873 506 821 511 848 514 833 518 734 526 783 526 681 536 762 536 713 543 771 542 767 549 826 551 696 562 738 562 725 566 779 574 800 581 780 585 665 582 713 601 596 617 634 625 360 661 164 668 0 654Z','21506b')
    p('M968 496 Q1017 494 1079 490 L1725 504 1800 720 1519 710 1492 697 1529 690 1415 682 1403 674 1421 669 1366 660 1261 659 1279 648 1374 643 1254 641 1202 632 1165 618 1234 608 1151 602 1166 597 1112 591 1147 580 1063 580 1010 573 1059 566 1021 562 1036 559 1023 554 975 546 1036 545 994 535 1027 528 957 527Z','1b4d65')
    p('M1352 560L1741 577 1689 716 1375 702 1488 689 1397 685 1368 680 1436 672 1430 660 1290 654 1305 649 1327 643 1265 633 1321 631 1325 619 1256 613 1309 607 1212 593 1265 591 1250 582Z','15374d')
    halo(937,544,134,154,'d4d6a6',.38)
    for j in range(1570):
        x,y=U(142,1710),U(500,694)
        t=(y-496)/198
        w=U(2,67)*(.38+t)
        c=choice(['0d2b49','80b9b5','6aabae','0e334f','8ec7c0'])
        scratch(x,y,w,U(.41,1.87)*(.36+t),c,U(.15,.58))
    for count,y,wd,depth,alpha in [(120,499,31,30,.76),(150,523,61,52,.81),(150,568,98,92,.59),(65,628,154,90,.31)]:
        glimmer(939,y,wd,depth,"ffe7af",count,alpha)
    for x,y,w in [(931,560,61),(851,629,96),(907,531,45),(962,603,51),(916,549,58),(873,610,62),(888,595,32)]:
        scratch(x,y,w,2.1,'ffefbd',.91)
    for x,y,h in [(927,542,4),(982,579,6),(882,623,5)]:
        sparkle(x,y,h,'ffefc5')
    for j in range(1380):
        x,y=U(0,1800),U(691,1080)
        w=U(8,103)
        scratch(x,y,w,U(.56,3.1),choice(['518793','93bfac','081c34','041b30']),U(.07,.35))
    glimmer(916,693,139,224,'f3d384',134,.41)
    for x in [1115,1268,1388,1461,1542,1598]:
        glimmer(x,683,54,117,'ffa752',26,.35)

def pane(x,y,w,h,glow=True,col=None):
    if glow:
        c=col or choice([MILK,'ffcf74','f8ab4e','f9c679'])
        b(x-.5,y-.55,w+1,h+1,'142137')
        b(x,y,w,h,c)
        if w>3.9:
            ln(x+w*.49,y,x+w*.49,y+h,'492936',.72)
            ln(x-.6,y+h*.39,x+w+.7,y+h*.39,'472c34',.7)
    else:
        b(x,y,w,h,'11253b')

def house(x,y,s,w=32,h=28,style=0,bright=.61):
    block(x,y,s)
    palette=choice([('35667a','1b3754','0b263d'),('638489','28475a','12334c'),('b69a78','34556a','172d44'),('447483','1a354d','102a44'),('c59062','594957','26374c'),('77938d','335667','1b2c44')])
    face,side,roof=palette
    peak=U(.35,.71)*w
    top=-h-peak
    span=U(.19,.6)*w
    if style==1:
        p(f'M0 0V{-h} L{w*.17} {top}H{w+span}L{w} {-h}V0Z',face)
        poly([(w,0),(w,-h),(w+span,top),(w+span*1.4,-h+4),(w+span*1.4,0)],side)
        poly([(-2,-h),(w*.17,top),(w+span+1,top),(w+1,-h)],roof)
        ln(0,-h+2,w,-h+2,side,1.8)
        ln(w*.17,top,w+span+1,top,'759499',1)
        if w>33 and peak>12:
            for j in [.28,.65]:
                b(w*j,-h-8,6,7,side)
                poly([(w*j-2,-h-7),(w*j+4,-h-12),(w*j+9,-h-7)],'0e253a')
                pane(w*j+1,-h-6,3,3.6,R.random()>.52)
    else:
        poly([(0,0),(0,-h),(w*.5,top),(w,-h),(w,0)],face)
        poly([(w,0),(w,-h),(w+span,-h+2),(w+span,0)],side)
        poly([(w*.5,top),(w*.5+span,top+2),(w+span+2,-h+2),(w-1,-h)],roof)
        l([(-2,-h+1),(w*.5,top-1),(w+2,-h+1)],roof,2.6)
        ln(-1,-h+1,w*.5,top,'91a99c',.85)
        pane(w*.5-1.7,-h-peak*.42,3.4,5.3,R.random()<bright)
        if w>33 and h>22 and R.random()<.53:
            for j in (.08,.9):
                ln(w*j,-h,w*j,-2,side,1.32)
            for j in (.55,1):
                ln(0,-h*j,w,-h*j,side,1.6)
            l([(1,-h),(w*.23,-h*.53),(w*.45,-h)],side,1.4)
    n=max(2,round(w/9.7))
    rows = max(1,round(h/12))
    for i in range(n):
        for j in range(rows):
            px=w*(i+.52)/n-1.93
            py=-h*(j+.77)/rows
            pane(px,py,3.74,h*.47/rows,R.random()<bright)
    if span>10:
        for j in range(rows):
            pane(w+span*.46,-h*(j+.82)/rows,3,h*.42/rows,R.random()<bright*.63)
    if R.random()<.61:
        b(w*.64,top-3.4,3.8,7.6,roof)
    end()

def church():
    # The clock is small enough to read as a round pool of light.
    block(1143,506,.93)
    # Nave, lower aisles, and bays
    p('M-37 0V-50L8 -96 93 -90 127 -47V1Z','795e50')
    p('M-13 -48L16 -98 93 -95 128 -47Z','112a42')
    p('M65 -93L94 -94 127 -48 120 -46Z','10243a')
    l('M-14 -48L16 -98 93 -95 128 -47','779198',1.4)
    p('M-34 -44L14 -94 44 -46V0H-34Z','cea369')
    p('M35 -6V-48H119V-1Z','425667')
    for x in [42,57,72,87,102]:
        p(f'M{x} -13 v-18 q0 -5 4 -9 q4 4 4 9v18Z','ffd582','162a3b',2.4)
        ln(x+4,-34,x+4,-12,'594550',1.1)
        ln(x+1,-25,x+7,-25,'594550',1)
        ln(x+11,-45,x+11,-5,'233545',2)
    p('M33 -15H121L129 -5H29Z','172b40')
    # Square tower, slate spire, louvers and warm clock face
    p('M-21 0V-137L17 -139 28 -132V-1Z','bf9669')
    p('M13 -2V-139L29 -131V-1Z','405368')
    p('M-22 -116L12 -117 29 -112V-108L12 -110H-22Z','82574a')
    p('M-23 -86L13 -87 30 -82V-78L13 -82H-23Z','29384a')
    p('M-20 -115V-130L-5 -145 12 -129V-115Z','e4b374')
    p('M-29 -129L-17 -151 -14 -180 -3 -258 7 -192 12 -157 30 -126 13 -131 -5 -151 -22 -132Z','0d223c')
    p('M-28 -130L-15 -164 -3 -258 -3 -165 -6 -148 -21 -134Z','36617a')
    l('M-28 -130L-16 -157 -3 -254','98b4af',1.3)
    ln(-3,-252,-3,-271,'10253d',1.7)
    ln(-8,-266,3,-266,'10253d',1.45)
    dot(-3,-254,2.3,'ffcf79')
    p('M-27 -129L-6 -151 16 -129 31 -126','172a40','162b41',1.5)
    p('M-22 -128L-6 -145 11 -129 -6 -136Z','a97c57')
    for x in [-15,-5,16,21]:
        wd=5.5 if x<10 else 2.8
        b(x,-131 if x<10 else -127,wd,12,'192a40',2)
        ln(x+wd*.48,-127 if x<10 else -125,x+wd*.48,-121 if x<10 else -118,'ffcd72',1.15)
    dot(-5,-101,10.3,'25283e')
    dot(-5,-101,8.1,'ffe1a0')
    l('M-5 -107V-101L-1 -99','593940',1.3)
    halo(-5,-101,27,27,'ffb656',.39)
    e(20,-98,3.8,7.1,'da9353','19283e',1.6)
    for x in [-14,0,18]:
        b(x,-68 if x<12 else -63,4.3,17,'203044',2)
    p('M-11 -1V-29 Q-6 -40 0 -29V-1Z','281d32')
    l('M-20 -78V-4M11 -80V-4','ecb874',2.0)
    end()

def town():
    R.seed(837)
    # Far bank rises toward the near right edge.
    shore='M950 500Q999 488 1053 466 L1165 468 1222 461 1379 437 1550 380 1800 330V647Q1610 590 1458 565 1337 545 1124 529 1050 518 950 500Z'
    p(shore,'15354b')
    for j in range(57):
        x=U(1007,1660)
        y=493-.11*(x-1020)+U(-3,26)
        house(x,y,U(.35,.79),R.randint(24,44),R.randint(18,33),R.randint(0,1),.49)
    for j in range(83):
        x=U(1050,1645)
        y=500-.07*(x-1110)+U(-4,26)
        fir(x,y,U(18,65),'123148','30556a')
    p('M1328 484L1468 456 1661 431V520L1328 519Z','17334a')
    for j in range(35):
        x=U(1005,1650)
        y=498+U(-3,13)
        house(x,y,U(.53,1.07),R.randint(23,41),R.randint(21,34),R.randint(0,1))
    church()
    for j in range(25):
        x=U(1024,1554)
        y=508+.091*(x-1080)+U(-3,6)
        fir(x,y,U(15,48),'0e293e','295569')
    for j in range(22):
        x=U(1218,1651)
        y=488-.113*(x-1051)+U(12,25)
        c=choice(['173d4d','1d4453','1b3c50','204555'])
        w=U(4,15)
        for i in range(7):
            dot(x+U(-.9,.9)*w,y+U(-.32,.82)*w,w*U(.39,.83),c)
    for j in range(70):
        x=U(1307,1641)
        y=512+.063*(x-1357)
        fir(x,y,U(13,39),choice(['132a41','142d44','1a354a']))
    x=988
    while x<1680:
        sc=min(1.18,.38+(x-988)/498)
        w,h=R.randint(21,44),R.randint(19,39)
        y=505+.123*(x-990)+U(-4,2)
        house(x,y,sc,w,h,R.randint(0,1),.72)
        x+=sc*w*U(1.01,1.34)
    p('M959 499Q1031 513 1128 521T1447 554Q1599 571 1730 599L1790 639Q1614 590 1447 571 1336 554 1124 532 1032 520 959 499Z','11263c')
    l('M973 503Q1033 513 1128 522T1447 555Q1599 572 1729 600','a28f6a',1.9)
    for x in [988,1025,1053,1098,1125,1174,1217,1268,1347,1390,1469,1533,1599]:
        y=505+(x-989)*.105
        sc=.39+(x-988)/572
        ln(x,y-15*sc,x,y+1,'102038',1.6*sc)
        halo(x,y-15*sc,13*sc,17*sc,'ffad58',.78)
        dot(x,y-15*sc,2.46*sc,'ffe9a3')
        glimmer(x,y+9*sc,16*sc,104*sc,'efac5f',31,.93)
        glimmer(x,y+8*sc,11*sc,61*sc,'ffe7a8',17,.91)
    for x in [1068,1110,1141,1167,1196,1235,1257,1297,1316,1374,1411,1439,1514]:
        y=514+(x-986)*.124
        glimmer(x,y,U(16,37),U(32,91),'ffad54',30,.73)
    glimmer(1143,535,37,118,'ffdc8b',37,.62)
    for x,y in [(1067,491),(1139,496),(1218,483),(1329,498),(1395,501),(1173,513),(1482,525)]:
        halo(x,y,43,33,'ffb95a',.31)

def vector(art,width):
    h=width*H//W
    return f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{h}" viewBox="0 0 {W} {H}" stroke-linejoin="round" stroke-linecap="round"><defs>' + ''.join(defs) + '</defs>' + ''.join(art) + '</svg>'

def bank():
    R.seed(145)
    for j in range(18):
        x=U(1020,1650)
        y=520+.104*(x-1128)+U(-4,-1)
        c=choice(['102838','12273c','0c283a'])
        w=U(3,9)
        for i in range(5):
            e(x+U(-.81,.81)*w,y+U(-.47,.62)*w,w*U(.5,.8),w*U(.59,1.24),c)
    p('M0 434L512 447 687 479 726 492 767 493 829 495 902 501 879 506 765 516 659 528 552 549 484 571 382 589 254 612 0 639Z','15374a')
    # A distant cutting between the hill and the river
    p('M0 445L884 497V506L0 575Z','234558')
    for n in range(14):
        t=n/14
        x=825-483*t**1.5
        y=444+x*.059
        w=23*t+9
        h=6+t*32
        p(f'M{k(x-w)} {k(y+6+h)}v{k(-h*.45)}q0 {k(-h*.59)} {k(w*.5)} {k(-h*.59)} t{k(w*.5)} {k(h*.59)}v{k(h*.54)}Z','0a1d34')
        l(f'M{k(x-w-.5)} {k(y+6+h)}v{k(-h*.45)}q0 {k(-h*.59)} {k(w*.5)} {k(-h*.59)} t{k(w*.5)} {k(h*.59)}','436070',.85)
    l('M0 445L884 497','819991',2)
    # Coaches follow the river around a bend.
    block(347,465,1,3.38)
    p('M-64 0L-61 -8 -52 -16 -31 -16 -20 -13 -3 -13V0Z','132136')
    p('M-59 -9L-51 -15H-43V-8Z','ffe3a0')
    b(-39,-12,11,5,'e9ad66',.65)
    b(-25,-11,21,4,'2e5160')
    b(-49,-4,46,1.25,'a75432')
    l('M-44 -15L-32 -22 -22 -14M-31 -22L-19 -26H-32','172941',1.5)
    halo(-63,-5,34,18,'fcb657',.72)
    dot(-62,-5,2.4,'ffdd8d')
    for j in range(7):
        sc=1.12-.1*j
        b(0,-16,84,17,'102233',2)
        b(0,-13,84,10,'24384b',2)
        b(2,-12,80,1,'ce8b4f')
        ln(3,-15,83,-15,'789898',.84)
        for i in range(8):
            x=5+9.66*i
            b(x,-10,6.7,5.4,choice(['e2934d','ffc05d','ffe699','ffe3a0']),.57)
            ln(x+4.8,-10,x+4.8,-5,'c77b48',.85)
        group('translate(87 0) scale(.89)')
    for j in range(7): end()
    end()
    p('M0 562L160 548 383 516 521 517 590 528 755 514 826 513 857 509 823 519 786 523 692 529 647 547 555 561 450 599 289 638 0 641Z','0f2b42')
    l('M303 631Q496 573 654 542T849 512','558184',1.4)
    for i in range(56):
        x=U(325,855)
        y=515+113*((855-x)/530)**1.75
        w=U(2,23)
        glimmer(x,y,w,57,'152d44',13,.78)
    for i in range(37):
        x=U(282,828)
        y=506+.000338*(x-870)**2
        c=choice(['12354b','18394e','0e2d41','0e2b3d'])
        h=U(.09,.23)*(910-x)
        fir(x,y,h,c,'2e5863')
    for j in range(8):
        x=276+49*j
        glimmer(x,550+(611-x)*.19,14,52,'f6b569',12,.48)
    p('M0 496Q312 578 586 735L0 895Z','0a2038')
    for j in range(40):
        x=U(0,441)
        y=652+(x-350)*.16
        fir(x,y,(512-x)*U(.38,.91),'0a2038','1d4154')
    for x in range(128,551,4):
        h=(567-x)*U(.06,.22)
        fir(x,506+x*.399,h,'0a2038','193446')
    # The exposed margins of the panorama, visible when the compartment
    # moves out of view. The same dark-blue pines return as broken reflections.
    R.seed(1335)
    p('M0 679L431 681 502 702 619 726 672 749 646 755 654 767 591 778 565 787 519 795 493 813 429 831 349 842 285 871 191 898 0 933Z','0c2239')
    p('M0 685L243 695 408 704 448 710 502 715 559 730 635 732 664 745 681 751 603 753 563 754 572 762 489 762 425 779 388 779 346 811 240 822 115 860 0 906Z','0a2038')
    p('M0 812L117 791 214 789 262 770 339 776 401 747 447 749 502 734 531 732 583 727 602 738 654 749 661 752 634 751 587 749 559 760 467 775 400 792 302 832 227 841 183 862 0 893Z','0b1a30')
    l('M-40 857L82 825 116 822 154 810 217 795 329 772 401 759 496 745 601 746 642 749','3a6570',2.5)
    for j in range(78):
        x=U(-37,638)
        y=748+(1-x/635)**2*101
        h=(681-x)*U(.13,.49)
        col=choice(['0b1b2c','0a1b32','0a1b31','08172d'])
        fir(x,y,h,col,'17384b')
        w=h*.264
        poly([(x-w,y+8),(x+U(-14,14),y+h*.94),(x+w*.71,y+9)],col,a=.79)
    # A little moonlight between the ripples at the point.
    for i in range(261):
        x=U(3,694)
        y=751+(1-x/635)**2*101+U(-4,179)
        scratch(x,y,U(9,94),U(.5,2.5),choice(['3e7c85','0c1931','142d46','0d263b']),U(.16,.66))
    for i in range(183):
        x=U(95,657)
        y=747+(1-x/635)**2*101+U(-5,11)
        scratch(x,y,U(5,51),U(.67,1.7),choice(['467c89','274457','6c9798']),U(.24,.88))
    p('M1615 556L1674 442 1738 420 1800 288V794L1663 777 1629 747 1504 726 1575 699 1625 658 1687 639 1660 603Z','102b41')
    for x in range(1650,1816,5):
        fir(x,582+U(0,41),U(87,167)+(x-1648)*.71,choice(['0f263c','132c3f']),'1c4051')
    p('M1800 626L1674 614 1612 638 1582 650 1534 660 1492 678 1455 686 1474 697 1410 706 1388 718 1411 720 1441 739 1477 747 1490 768 1573 765 1631 781 1728 825 1779 817 1800 850Z','112c43')
    for j in range(38):
        x=U(1618,1703)
        fir(x,U(611,637),U(52,148),choice(['0c243b','112b42']),'234453')
    for i in range(76):
        x=U(1572,1857)
        y=666+(x-1580)*.33+U(-22,32)
        h=.83*(x-1551)*U(.55,1.4)
        fir(x,y,h,choice(['0e213a','0c2139','0c1e36']),'1e3c4c')
        poly([(x-h*.13,y+2),(x,y+h*.85),(x+h*.17,y+16)],'0b2038')
    for j in range(390):
        x=U(1437,1800)
        y=666+(x-1580)*.33+U(7,171)
        scratch(x,y,U(3,71),U(.61,2.85),choice(['3c6672','12273e','0d1c33']),U(.21,.68))
    glimmer(847,819,169,215,'efdda0',86,.23)
    glimmer(986,721,136,219,'98beb0',116,.28)
    for j in range(190):
        x,y=U(505,1456),U(710,1033)
        scratch(x,y,U(9,95),U(.63,2.3),choice(['32677b','779fa4','366575']),U(.19,.48))

def glass():
    # Angular shards of light drifting across the glass
    p('M116 652L491 -143H541L195 651Z','8dc7c8',a=.061)
    p('M185 737L608 -190H616L249 740Z','abe5e6',a=.047)
    p('M1261 679L1549 -32H1708L1364 698Z','b1d1b4',a=.05)
    p('M1391 730L1739 -87H1771L1411 736Z','abd7d6',a=.054)
    halo(336,349,191,362,'f0a969',.14)

def rounded(x,y,w,h,r):
    return f'M{x+r} {y} h{w-2*r}q{r} 0 {r} {r}v{h-2*r}q0 {r} {-r} {r}h{2*r-w}q{-r} 0 {-r} {-r}v{2*r-h}q0 {-r} {r} {-r}Z'

def frame():
    R.seed(365)
    grad('walnut',['241e30','764137','9d5838','533137','2f2130','101a30'],'h',[0,.19,.34,.58,.77,1])
    grad('goldline',['3b2a32','bc7842','f9c16b','a06440','784936','f6b86b','563332'],'h',[0,.09,.32,.51,.65,.89,1])
    grad('bead',['6e3d32','b36a3b','de9d59','6b3832','301f2d'])
    grad('sill',['0e2035','284158','14243b','181a2c','623936','362533'])
    grad('interior',['16192d','322135','0a1b30'])
    outer='M-2 -2V1082H1802V-2Z'
    hole=rounded(194,39,1412,642,127)
    p(outer+hole,'@walnut')
    for d,w,c in [(58,20,'101529'),(44,7,'271d2b'),(39,3,'@goldline'),(33,4,'291e29'),(17,6,'412736'),(14,2.5,'@goldline'),(8,8,'0d1729'),(4,3,'1c2b3b'),(1,3.2,'081729')]:
        l(rounded(194-d,39-d,1412+2*d,642+2*d,127+d),c,w)
    # Rail below the window beveled into a few bands of polished wood
    b(88,701,1638,315,'@walnut')
    b(109,698,1597,36,'@sill',10)
    b(98,719,1611,30,'@walnut',8)
    b(105,719,1598,3,'@goldline',1.5)
    b(113,723,1556,4,'21182b')
    b(121,735,1558,2,'4c2b30')
    b(130,750,1562,21,'0e192b')
    l('M289 683H1511','9f704a',2.6,.83)
    b(321,686,1156,3,'4c4541',1)
    b(234,691,1318,3,'@goldline',1)
    halo(628,723,351,59,'ffa953',.4)
    for j in range(58):
        x=U(175,1549)
        scratch(x,U(692,727),U(16,135),U(.5,1.5),'eab271',U(.09,.36))
    # A paired brass sliding-window catch
    for x in (417,1370):
        block(x,684)
        b(-34,-3,68,14,'281d29',5)
        b(-32,-4,64,9,'@bead',3)
        for j in [-24,24]:
            dot(j,0,1.8,'402532')
        b(-13,-10,26,13,'@bead',4)
        b(-9,-7,18,12,'583433',2)
        b(-7,-21,14,19,'@walnut',5)
        b(-20,-24,40,8,'@bead',3)
        ln(-15,-22,13,-22,'ffc773',.86)
        end()
    # Warm pool reflected by the varnished frame
    halo(646,38,470,95,'ffa34f',.36)
    l('M398 14H936','fdb564',.8,.53)

def tassel():
    block(144,443)
    # The two strands of the cord loop into a Turk's-head knot.
    l('M44 -8Q47 68 9 87Q-24 61 -8 -15','170e22',14)
    l('M44 -8Q47 68 9 87Q-24 61 -8 -15','9b5935',10)
    l('M44 -8Q47 68 9 87Q-24 61 -8 -15','dda35d',4)
    for i in range(12):
        t=i/12
        x=44+3*t-36*t*t
        y=-8+152*t-57*t*t
        ln(x-4,y-3,x+4,y+2,'5b3834',2.3)
        ln(x-2,y-1,x+4,y+3,'ffcd72',1.5)
    dot(9,87,8,'b97649')
    p('M8 99Q-12 102 -12 143T-27 204Q6 217 40 213C18 173 48 107 8 99Z','@tassel')
    for j in range(18):
        t=j/17
        x=-26+65*t
        y=205+sin(t*2.33)*11
        l(f'M{k(4+9*t)} 103C{k(-24+72*t)} 122 {k(1+x)} 176 {k(x)} {k(y)}',choice(['ffb960','482234','593239','e79043']),U(.83,1.6),.67)
    e(8,102,17,18,'@tassel')
    for y in [89,104,116]:
        b(-9,y-2,34,5,'@bead',2.5)
        ln(-5,y,17,y,'f6c574',.82)
    l('M-6 98Q11 94 23 101 M-3 113Q12 118 23 108','5d3231',2)
    end()

def drape(right=False):
    if right:
        group('translate(1800 -15) scale(-.88 .99)')
    else:
        group('')
    flap='M-34 -29H444Q413 1 392 79C355 214 233 382 195 420Q182 431 198 451C240 530 220 651 341 783L-34 827Z'
    p(flap,'@cloth','081627',6.4)
    clip('clipR' if right else 'clipL',flap)
    # Sweeping sections of velvet, with narrow lines for the folds' turning edges.
    p('M-8 -13H174C123 103 159 308 81 441C103 556 88 664 132 801H-12Z','091a34')
    p('M254 -31C201 96 217 267 122 431C151 553 123 690 188 800H99C69 650 129 485 78 432C156 252 121 172 154 -31Z','173752')
    p('M284 -40C212 120 248 245 131 434C179 549 160 713 259 819H195Q118 638 124 438C207 236 190 117 221 -29Z','091d37')
    p('M333 -29C261 190 253 275 132 438C230 557 157 667 281 811H231C135 653 200 559 132 434C253 240 184 166 282 -32Z','23506a',a=.82)
    p('M356 -8C324 94 295 247 151 431C212 497 203 655 293 775L344 789C253 650 235 552 195 429C330 228 375 172 460 -29Z','16324c')
    p('M314 -12C247 206 283 222 138 434C224 527 174 655 289 783L314 787C241 606 202 494 150 430C324 215 316 115 382 -39Z','0e2137')
    p('M367 -14Q299 250 166 430Q228 506 232 573Q222 484 176 429Q326 218 413 -12Z','366179',a=.66)
    p('M192 -37Q134 305 92 403Q182 215 192 -37Z','2b546a')
    p('M109 -40Q33 255 1 379C93 192 72 122 143 -31Z','102c45')
    p('M9 442C75 485 61 643 51 728Q107 584 60 459Z','08142b')
    p('M28 452Q-12 639 36 781Q25 571 46 448Z','12314a')
    for d in range(4):
        l(f'M{213+5*d} -2 Q{204-3*d} 269 117 405','356076',1.15,.48)
        l(f'M{391+4*d} -4 Q{310+6*d} 248 176 412','508093',1.03,.43)
        l(f'M{116+4*d} 458 Q{123+4*d} 684 {169+6*d} 740','43748a',1.18,.31)
    trim='M453 -43C383 89 371 168 315 250Q253 347 179 430Q213 485 226 595T356 829'
    l(trim,'0a1a30',32)
    l(trim,'61383a',17)
    l(trim,'c9884e',11)
    l(trim,'694741',8)
    l(trim,'234455',5)
    l(trim,'d59659',1.1)
    end()
    l('M441 -23Q410 8 392 79C355 214 233 382 195 420Q182 431 198 451C240 530 220 651 341 783','bb8555',2,.83)
    # A pair of looped, twisted gold ropes
    for i in [0,14]:
        path=f'M-42 {390+i} Q91 {464+i} 201 {415+i}'
        l(path,'0b1126',18)
        l(path,'754132',14)
        l(path,'d28b46',9)
        for j in range(34):
            t=j/33
            x=-42*(1-t)**2+182*t*(1-t)+201*t*t
            y=(390+i)*(1-t)**2+2*(464+i)*t*(1-t)+(415+i)*t*t
            slope=(148-246*t)/(266-46*t)
            ln(x-5,y+5-4*slope,x+4,y-5+4*slope,'4c2c32',3)
            ln(x-3,y+5-4*slope,x+5,y-4+4*slope,'f7b362',1.7)
    tassel()
    end()

def curtains():
    R.seed(78)
    grad('cloth',['081329','183956','0f2d47','28506a','112b47','0c1a2c'],'h',[0,.24,.48,.73,.88,1])
    grad('tassel',['3e2230','89402a','c77b3a','f2b05c','935131','3d2631'],'h',[0,.21,.37,.51,.78,1])
    drape()
    drape(True)
    halo(352,430,257,416,'d97d35',.11)
    # Slightly darker wing of the compartment farther from the lamp.
    grad('shadeR',[('081629',0),('081629',.41)],'h')
    b(1422,0,378,H,'@shadeR')

def seat(flip=False):
    group('translate(1800 0) scale(-1 1)' if flip else '')
    seatpath='M-23 554Q8 549 45 561L246 629Q284 645 289 683L318 866 415 924 429 1116H-23Z'
    p(seatpath,'@velour','071326',8.6)
    clip('seatR' if flip else 'seatL',seatpath)
    halo(255,729,166,173,'5c8490',.39 if not flip else .16)
    for j in range(5):
        x=-38+70*j
        t=554+x*.32
        p(f'M{x-32} {t}Q{x+5} {t+18} {x+8} {t+61}L{x+20} {t+253}Q{x+41} {t+311} {x+94} 971L{x+60} 984Q{x+4} {t+290} {x+7} {t+255}L{x} {t+66}Q{x-2} {t+22} {x-38} {t+10}Z','071628',a=.74)
        l(f'M{x-35} {t-1}Q{x+8} {t+16} {x+7} {t+59}L{x+18} {t+239}','628488',1.51,.43)
        p(f'M{x-55} {t+25}Q{x-23} {t+18} {x-10} {t+47}Q{x-25} {t+34} {x-55} {t+25}Z','5a8891',a=.36)
        for i in [0,1]:
            y=t+104+i*81
            x0=x+6+i*4
            p(f'M{x0} {y}l-23 -27 21 14 23 -15 -17 26 13 22 -16 -13 -18 13Z','0c192c',a=.62)
            e(x0,y,5.1,7.7,'0b152a','365166',1.52)
    p('M-15 855Q223 850 311 864L422 932 428 1069 -20 1090Z','091529')
    p('M0 867Q163 848 284 912L310 977 0 998Z','13273b')
    end()
    seam='M-20 568Q8 562 41 573L242 639Q274 653 279 685L306 867'
    l(seam,'061224',5.8)
    l(seam,'8c6048',2.1)
    l('M4 562Q19 559 56 570L245 634Q278 648 283 686','769397',2,.68)
    for i in range(33):
        x=45+6*i
        y=577+(x-45)*.323
        ln(x,y,x+3.1,y+1,'d39752',.87,.84)
    end()

def table():
    R.seed(179)
    grad('velour',['0b1830','10223c','173247','12213a','122337'],'d')
    seat()
    seat(True)
    grad('tablebase',['281a2a','80422e','653334','321d2c','14192b'],'h',[0,.28,.56,.84,1])
    grad('tablelamp',['efaf57','d6843a','a6522e',('834635',.04)],'r',[0,.29,.71,1])
    grad('tablefall',[('100f27',0),('181127',.24),('10162b',.78)])
    # The table has a brass inlay with a curved corner and a rubbed walnut top.
    shape='M439 745H1361Q1427 745 1465 769L1935 1091H-135L335 769Q373 745 439 745Z'
    p(shape,'@tablebase','0b1528',9)
    clip('wood',shape)
    e(655,802,762,352,'@tablelamp')
    b(0,743,1800,364,'@tablefall')
    for i in range(10):
        y=742+17*i+2.68*i*i
        l(f'M-90 {k(y)}Q887 {k(y+3.4)} 1820 {k(y-1)}','53242c',2,.66)
        l(f'M-90 {k(y+.94)}Q831 {k(y+3.9)} 1884 {k(y-.2)}','dda15c',.71,.55)
    for j in range(208):
        x,y=U(-152,1660),U(747,1080)
        wd=U(26,466)
        d=U(-1.3,2.1)
        l(f'M{k(x)} {k(y)}q{k(wd*.19)} {k(d*2.4)} {k(wd*.45)} {k(d)}t{k(wd*.54)} {k(d*-1.5)}',choice(['f5a554','240f27','c87c4a','77312f','ffe294']),U(.55,2.2),U(.08,.35))
    for j in range(216):
        x,y=U(-38,1660),U(749,1080)
        scratch(x,y,U(4,164),U(.61,2.25),choice(['f3bd75','5d2930','251629','96422e']),U(.14,.43))
    # Patterns in the grain around knots
    for x,y,sc in [(320,916,1.2),(1540,984,1.6),(798,781,.87),(560,1053,1.7),(1276,760,.75),(1226,1072,1.3),(159,1036,.84)]:
        block(x,y,sc)
        for j in range(7):
            d=U(3,19)
            l(f'M-189 {k(d*.73)}Q-78 {k(d*.25)} -29 {k(d*-1.5)} Q7 {k(d*-2)} 38 {k(d*-1.4)}T182 {k(d*1.4)}',choice(['371625','a95732','d47737']),U(.62,1.12),.36)
        e(0,0,20,3,'62212b',a=.41)
        end()
    border='M20 1090L398 767Q410 756 452 756H1348Q1397 756 1412 767L1780 1090'
    l(border,'2a1726',7)
    l(border,'@goldline',3.7)
    l('M47 1090L410 771Q426 761 452 761H1348Q1384 761 1401 771L1753 1090','@goldline',1.5)
    halo(630,822,525,203,'ffc462',.48)
    halo(418,966,328,202,'ffa349',.24)
    end()
    l('M-135 1091L335 770Q372 746 439 746H1361Q1427 746 1465 770L1935 1091','@goldline',3.7)

def brass():
    grad('bronze',['271b2b','7b412b','d38540','f8bc62','613631','122033','163041','6d4337','f3ad54','412533'],'h',[0,.09,.19,.27,.38,.49,.68,.84,.94,1])
    grad('bronzeDeep',['301c29','7d4129','fbbd61','b36835','38252d','11243c','142235','4a2c2c','e3a255','492932'],'h',[0,.11,.16,.21,.34,.49,.71,.91,.96,1])
    grad('rim',['2c1c2c','ae5a27','f7b659','ffe29a','9f572e','4e282b','c2743e','ffda7e','653031'],'h',[0,.06,.16,.28,.45,.56,.79,.92,1])
    grad('cast',['bd7537','efa955','825037','3a2230','1d1b2d','b67341'],'v',[0,.22,.35,.56,.83,1])
    grad('enamel',['152038','563234','991827','16334b','255269','182b42','0a1429','8d5035'],'h',[0,.09,.1,.16,.24,.36,.89,1])

def collar(y,w,h=7,ey=3,base='@bronze'):
    path=f'M{-w} {y}V{y+h}Q0 {y+h+ey*2} {w} {y+h}V{y}Z'
    p(path,base,'2d1d27',1.25)
    e(0,y,w,ey,'@rim','8d482b',.82)
    l(f'M{-w+.5} {y+.8}Q0 {y+.8+ey*2} {w-.5} {y+.8}','ffe09a',.93,.85)

def lampbase():
    halo(-34,798,219,64,'551e21',.64)
    e(-18,799,125,22,'5b2c24',a=.42)
    e(-4,795,100,19,'1c1322')
    collar(783,96,12,14,'@bronzeDeep')
    # Foot, reflecting window blue on the dark side
    p('M-89 783Q-72 762 -42 758L-21 747 19 747 44 758Q70 761 89 783Q0 810 -89 783Z','@bronze','241825',2)
    p('M-82 783Q-49 759 -28 764Q-31 773 -46 784L-63 788Z','fbba55',a=.77)
    p('M-60 781Q-44 758 13 756C52 756 73 774 79 781Q29 792 -16 787Z','402531',a=.56)
    p('M-61 785Q-46 761 -39 770L-42 783Z','ffde82')
    p('M-28 786Q-15 763 10 766L12 782Q-1 787 -28 786Z','14243a')
    p('M-56 786L-36 787 -5 792Q32 793 82 783Q41 800 -56 786Z','101c30')
    l('M-90 782C-76 795 45 802 89 782','ffdd88',2.2)
    l('M-49 795Q-8 800 7 797','b97a47',.9)
    collar(758,44,6,6)
    collar(750,36,5,5)
    p('M-33 749Q-9 734 -15 703H15Q9 734 33 749Q0 757 -33 749Z','@bronze','251a28',1.6)
    p('M-27 748Q-10 730 -14 710L-9 725 -13 750Z','f9b54e')
    collar(703,20,6,2.2)
    collar(696,23,5,2.4)
    p('M-21 691Q-11 616 -14 563L14 563Q11 616 21 691Z','@enamel','181822',2.5)
    l('M-13 570Q-10 616 -16 691','ffb85e',2.2,.67)
    ln(15,574,18,692,'e0a863',1.4)
    for j in range(4):
        x=-9.6+j*3.4
        ln(x,570,x-3.1,693,'72a29b',1.1,.49)
    collar(688,22,5,2)
    collar(679,20,6,2)
    collar(563,18,6,2)
    collar(554,21,7,2)
    # Pear-shaped turned fitting supporting the shade
    b(-14,420,28,63,'@bronze')
    p('M-16 553Q-14 539 -25 527C-52 498 -18 491 -17 478L-17 456H17V478C17 491 49 498 25 527Q14 540 16 553Z','@bronze','45232c',2)
    p('M-18 531Q-34 509 -12 493Q-10 508 -18 531Z','fed577')
    p('M-29 503Q-2 506 23 493Q-19 470 -29 503Z','ffb652',a=.56)
    l('M7 546L5 530Q17 519 13 503','1c1926',5,.72)
    collar(484,20,5,2)
    collar(478,26,5,2)
    collar(447,19,7,2)
    collar(537,20,3,2)
    sparkle(-56,792,6,'ffeca1')
    sparkle(-9,481,9,'ffe8a0')
    # A beaded pull with a small counterweight
    l('M58 418Q57 528 64 570','241e2d',2)
    for j in range(29):
        t=j/28
        x=58-2*t+8*t*t
        y=421+148*t
        dot(x,y,2.23,'583733')
        dot(x-.4,y-.82,1.44,'e09742')
        dot(x-.8,y-1.1,.65,'ffe69d')
    p('M64 563C64 575 75 578 73 587Q71 594 64 594C48 592 56 579 64 563Z','@bronze','1a1a2a',1.7)
    ln(61,581,60,586,'ffdd84',1.5)

def lampshade():
    # Pleats open gradually from the top ring and recede around the sides.
    grad('silk',['bb5326','ef8d36','ffbd58','ffe287','ffe798','ffcd62','e6772a'],'h',[0,.08,.27,.48,.62,.87,1])
    grad('silkedge',[('b34726',.58),('ec8129',.11),('ffe79c',.44),('ffce57',.62)],'v',[0,.24,.7,1])
    grad('silkglow',[('fff8ca',.79),('fff2b6',.38),('ffde80',.03)],'r')
    grad('hem',['9f4230','d67130','ffc654','eb7a2a','af4430'],'h')
    # Cap and finial
    p('M-17 256Q-5 244 -6 228H6Q7 246 17 256Z','@bronze','231a29',1.55)
    e(0,222,9,14,'@bronze','321d28',1.65)
    p('M0 202L4 212 0 220 -4 211Z','@rim')
    collar(234,11,4,1)
    collar(244,22,9,4)
    e(0,253,89,13,'@cast','923b23',2)
    e(0,446,166,23,'ffce62','ac522b',3.5)
    e(0,449,158,19,'ffe88c')
    # The bottom edge of the silk is scalloped on each side of the seam
    base='M-89 252Q-99 356 -166 444C-133 461 109 470 166 444Q99 356 89 252Q0 235 -89 252Z'
    p(base,'@silk','bc5726',3)
    clip('silkpanel',base)
    b(-170,235,340,233,'@silkedge')
    e(0,369,152,123,'@silkglow')
    for i in range(28):
        u,v=(-pi/2+i*pi/28,-pi/2+(i+1)*pi/28)
        a,c=sin(u),sin(v)
        x1,x2=a*89,c*89
        x3,x4=a*171,c*171
        y1=252-9.5*cos(u)
        y2=252-9.5*cos(v)
        z=abs(a+c)/2
        path=f'M{k(x1)} {k(y1)}Q{k(98*a)} 348 {k(x3)} 451L{k(x3+(x4-x3)*.49)} 471Q{k(100*(a+c)*.5)} 348 {k((x1+x2)*.5)} {k((y1+y2)*.5)}Z'
        p(path,'c26428',a=.13+z*.17)
        path=f'M{k(x2)} {k(y2)}Q{k(98*c)} 348 {k(x4)} 451L{k((x3+x4)*.5)} 471Q{k(100*(a+c)*.5)} 348 {k((x1+x2)*.5)} {k((y1+y2)*.5)}Z'
        p(path,'ffedb9',a=.21+.12*(1-z))
        l(f'M{k(x1)} {k(y1)}Q{k(98*a)} 348 {k(x3)} 454','dd7333',1.2,.37)
    # Subdued edges and a broad diffused light under the shade
    halo(1,375,165,142,'fff8be',.79)
    end()
    top='M-89 252Q0 233 89 252'
    l(top,'7e392b',8)
    l(top,'f7aa4b',5)
    l('M-89 258Q0 239 89 258','9a4326',2.5)
    l('M-89 262Q0 243 89 262','ffe593',1.7)
    # Lower braid and silk fringe
    edge='M-166 444Q-45 473 110 454Q146 450 166 444'
    l(edge,'862f28',8.5)
    l(edge,'ed8134',5.8)
    l(edge,'ffcc67',2.7)
    l('M-161 438Q-46 468 109 448Q141 444 161 439','b35028',3)
    l('M-157 434Q-39 463 109 444Q140 440 158 435','ffda7c',1.45)
    for j in range(114):
        x=164*sin(-pi/2+pi*j/113)
        y=446+14.5*(1-(x/164)**2)
        th=U(5.9,10.9)
        ln(x,y,x+U(-1,1),y+th,'b85523',1.67)
        ln(x-.7,y+1,x-.6,y+th-1,'ffe086',1.11)
    l('M-86 251Q-100 354 -167 443','ffbf57',3.1,.8)
    l('M89 252Q97 357 165 441','ffcf70',2.8,.81)
    halo(-5,454,166,93,'ffe879',.47)
    halo(0,471,84,66,'ffee87',.51)

def lamp():
    R.seed(65539)
    brass()
    block(643,0)
    halo(5,363,324,355,'f3a447',.24)
    halo(3,400,236,269,'ffc74c',.22)
    lampbase()
    group('translate(0 -25)')
    lampshade()
    end()
    end()

def leaf(side,u,v,dy=0):
    """Project a page, carrying the ruled strokes over its corrugated surface."""
    cx=934-58*v
    width=(255+176*v if side<0 else 270+192*v)
    pitch=-side*u*(11+14*v)
    crown=(1-exp(-13*u))*exp(-1.57*u)
    x=cx+side*(width*u+crown*5)
    y=810+221*v+pitch-crown*(36+18*v)+dy
    if side<0:
        y+=2*sin(u*pi*2.3)-v*max(0,u-.88)**2*353
    else:
        y+=2*sin(u*pi*3.2)-v*max(0,u-.75)**2*82
    return x,y

def traverse(side,v,lo=0,hi=1,dy=0,steps=45):
    return [leaf(side,lo+(hi-lo)*i/steps,v,dy) for i in range(steps+1)]

def page(side,lo=0,hi=1,start=0,stop=1,dy=0):
    return traverse(side,start,lo,hi,dy)+traverse(side,stop,hi,lo,dy)

def embossed(side,x0,x1,y0,y1,c,w,alpha):
    pts0=page(side,x0,x1,y0,y1)
    l(pts0+[pts0[0]],c,w,alpha)

def bookstack():
    # Cast shadow from the cover, the leather spine and the cut edges.
    grad('leather',['42232e','8c3334','4d2029','77302d','271d2a'],'h',[0,.22,.52,.71,1])
    grad('leafedge',['915039','b97943','e3a657','82422e','d99959','67302a'],'h')
    grad('edgeright',['773d30','c48b55','a4744c','915936','351f29'],'h')
    grad('pgleft',['f1b350','ffdc84','ffdc8e','ffd985','efae5c','b46334','753629'],'h',[0,.08,.42,.72,.91,.976,1])
    grad('pgright',['75412d','e79e53','ffe399','ffdd99','efba70','c48a55'],'h',[0,.033,.151,.42,.71,1])
    grad('leafShade',[('ffd780',0),('f9b854',.06),('914031',.51)],'v',[0,.56,1])
    halo(869,1019,784,106,'100e23',.85)
    for side in (-1,1):
        pts0=page(side,0,1.11,-.018,1.058,25)
        poly(pts0,'180f21',a=.82)
    for side in (-1,1):
        pts0=page(side,0,1.069,-.009,1.018,21)
        poly(pts0,'331c27','160f1e',5.9)
        poly(page(side,0,1.067,-.011,1.02,14),'@leather','241729',2.8)
        embossed(side,.02,1.042,-.006,1.014,'ffb351',1.77,.68)
    p('M817 1043Q876 1083 939 1044L921 997H842Z','421e24','18101d',3.4)
    l('M828 1045Q872 1074 927 1047','be6c38',1.92)
    for side in (-1,1):
        poly(page(side,0,1.017,0,1.003,14),'@leafedge' if side<0 else '@edgeright','44262a',2.1)
        for j in range(6):
            v=1+U(-.004,.002)
            t=U(0,1)
            line=traverse(side,v,0,1.013,1+2.55*j)
            l(line,choice(['ffc96e','753321','985332','64352d','ce8d4f']),U(.63,1.34),.91)
            l([leaf(side,1.013,.02,1+2.3*j),line[-1]],'6f3628',.96,.73)
            l(traverse(side,v,t*.6,t*.4+.6,2+2.7*j),'f4b561',.94,.74)
        poly(page(side,0,1.012,0,.999,4),'@leafedge')
        poly(page(side),'@pgleft' if side<0 else '@pgright','8a422c',1.51)
        poly(page(side),'@leafShade')
        l(traverse(side,0),'ffe6a9',1.82,.89)
        l(traverse(side,1),'ffd481',1.57,.83)
    p('M932 807Q913 873 873 1031L879 1035Q919 874 936 805Z','a35430',a=.63)
    l('M934 813Q909 899 876 1031','6a341e',1.74,.88)
    l('M937 812Q911 899 878 1033','ffd87b',1.63,.86)
    p('M767 1036Q795 1064 841 1088L788 1088 719 1038Z','421923',a=.57)
    p('M733 1020L766 1023Q764 1044 824 1077L797 1073 791 1088Q731 1057 733 1020Z','a33024','672327',1.5)
    p('M735 1022L745 1025Q757 1060 799 1082L790 1085Q727 1055 735 1022Z','d24c2d')
    l('M762 1024Q776 1052 812 1072','f28c39',1.51,.95)

def markings(side):
    R.seed(59 if side<0 else 891)
    color='314a57'
    ox='9b332b'
    embossed(side,.073,.933,.126,.883,color,1.27,.81)
    embossed(side,.067,.944,.116,.894,ox,.95,.76)
    # A faint register of alternate rows, the paper ruled for twelve entries.
    for j in range(12):
        v=.19+j*(.693/12)
        if j%2==1:
            poly(page(side,.073,.933,v,v+.693/12),'903428',a=.063)
        l(traverse(side,v,.073,.933),ox if j%3==0 else color,1.14 if j%3==0 else .82,.64 if j%3==0 else .49)
    cols=[.074,.205,.322,.437,.557,.675,.793,.932]
    if side<0:
        cols=[1.006-x for x in cols[::-1]]
    for x in cols[1:-1]:
        strong=x==cols[1 if side>0 else -2]
        l([leaf(side,x,.125),leaf(side,x,.884)],ox if strong else color,1.58 if strong else .83,.71)
        if strong:
            l([leaf(side,x+.008,.124),leaf(side,x+.008,.883)],'9a4a34',.9,.66)
    if side<0:
        l(traverse(side,.061,.74,.929),color,1.4,.81)
        l(traverse(side,.08,.57,.93),color,1.2,.74)
    else:
        l(traverse(side,.052,.105,.273),color,1.3,.8)
        l(traverse(side,.08,.106,.429),color,1.28,.83)
    # Flecks of manuscript ink, deliberately without legible glyphs.
    for j in range(13):
        v=.166 if j==0 else .224+(j-1)*.05775
        for i in range(len(cols)-1):
            if R.random()<.135 and j>0: continue
            col=ox if (j==0 or i in ([0] if side==1 else [6])) else color
            u0=cols[i]+U(.011,.036)
            stop=cols[i+1]-U(.017,.039)
            ctr=0
            while u0<stop and ctr<=8:
                x,y=leaf(side,u0,v+U(-.007,.004))
                x1,y1=leaf(side,u0+U(.007,.023),v+U(-.009,.009))
                if j>0 and R.random()<.42:
                    l([(x,y),(x+U(-1.68,2.1),y-U(.7,4.3)),(x1,y1)],col,U(.8,1.83),U(.58,.93))
                else:
                    ln(x,y,x1,y1,col,U(1.03,2.58),U(.51,.91))
                u0+=U(.011,.027)
                ctr+=1
    # Two loose pencil loops mark candidate entries.
    marks=[(.49,.397,1.04),(.252,.58,.82)] if side<0 else [(.59,.502,1.14)]
    for u,v,sc in marks:
        x,y=leaf(side,u,v)
        block(x,y,sc,-3)
        l('M-11 6C-41 -4 -6 -13 12 -8C31 -4 19 11 -4 9Q-18 8 -22 5','a03026',2.12,.86)
        l('M-2 9Q22 10 25 -2','b83629',1.18,.94)
        end()
    if side<0:
        x,y=leaf(side,.80,.94)
        for j in range(3):
            ln(x+j*17,y-j*.73,x+7+j*17,y-j*.73-1.1,ox,1.74,.78)
    else:
        x,y=leaf(side,.86,.934)
        ln(x-29,y+.94,x+26,y-.48,color,1.4,.78)

def book():
    R.seed(31)
    bookstack()
    for side in (-1,1):
        markings(side)
    # Dog-ear on the top right page
    poly([leaf(1,.87,0),leaf(1,.915,.124),leaf(1,1,.089)],'593020',a=.47)
    poly([leaf(1,.87,0),leaf(1,.927,.09),leaf(1,1,.089)],'f5bc70','edbb72',1.5)
    l([leaf(1,.87,0),leaf(1,1,.089)],'ffe099',1.48,.77)

def pen():
    block(981,957,.97,-16)
    grad('blackink',['09172e','224159','2d4a5a','14203b','071025','151a2d','382636'],'v',[0,.07,.18,.31,.58,.91,1])
    grad('goldink',['8f482a','fbcc70','ffde88','b06f34','552631','85432a','df8640'],'v',[0,.22,.31,.48,.76,.87,1])
    # The nib and its reflection in the varnished barrel
    e(157,16,132,12,'632a20',a=.24)
    p('M0 3L39 -1 188 4 291 5Q306 15 293 27L203 26 193 23 57 20Z','652f23',a=.58)
    p('M-3 0Q21 -4 29 -11L49 -8 47 8 29 10Q19 3 -3 0Z','@goldink','4a2930',1.3)
    l('M2 0L20 -.5','401d30',1.32)
    dot(21,-.6,2.05,'382033')
    l('M17 -4L29 -9 46 -7M16 3L29 7 45 6','ffdf86',1.14)
    p('M40 -9Q58 -7 80 -12H195V12H80Q57 8 40 10Z','@blackink','100d1f',1.2)
    for x,h,w in [(40,20,4),(76,23,5),(84,24,2)]:
        b(x,-h*.5,w,h,'@goldink',1.3)
    b(164,-14,117,28,'@blackink',4,s='151325',sw=1.1)
    p('M272 -14 Q301 -14 301 0 Q301 14 272 14Z','@blackink','181527',1.1)
    for x,w in [(164,9),(177,2),(181,1.7),(281,3.7)]:
        b(x,-14,w,28,'@goldink',1)
    p('M210 -6L285 -8V-3L217 -2Q209 5 206 -1Z','@goldink','352031',.9)
    ln(209,-5,282,-7,'ffe88d',1.48)
    l('M91 -9H129M87 -9H109M142 -9H152','729796',.83)
    l('M192 -11H258','639695',1.2)
    sparkle(168,-10,5.1,'fff0bd')
    end()

def ticket():
    R.seed(753)
    grad('ticket',['dfa057','f8c977','e9a64f','ab5831'],'d',[0,.32,.74,1])
    # A clipped card-stock ticket with a winged wheel and punched holes
    group('matrix(.99 .169 -.57 .79 343 853)')
    b(1,12,278,112,'1f1220',6,a=.49)
    shape='M0 11Q11 11 11 0H267Q267 11 278 11V100Q267 100 267 111H11Q11 100 0 100Z'
    p(shape,'@ticket','7d3023',2.6)
    indigo='24374a'
    red='ad3923'
    for x in [8,12]:
        b(x,x,278-2*x,111-2*x,None,5,.94,indigo,1.6 if x==8 else 1.1)
    for j in range(41):
        x=17+j*6
        l(f'M{x} 15l3 2.7 3 -2.7 M{x} 96l3 -2.7 3 2.7',red,1.2)
    for i in range(15):
        for x in [23,186]:
            dot(x,22+i*4.75,1.05,indigo)
    for x in [41,166,217,246]:
        ln(x,20,x,92,red,1.6)
    for y in [23,28,83,88]:
        ln(54,y,153,y,indigo,1.35)
    for i in range(5):
        ln(193+i*4,31,193+i*4,83 if i!=2 else 71,red,1.74)
    for j in range(34):
        dot(235,3+j*3.2,.93,'694032')
    for y in [37,53,69]:
        dot(257,y,3.8,'4d2720')
        dot(257,y+1,2.3,'96502d')
    for sign in [1,-1]:
        group(f'translate(104 54) scale({sign} 1)')
        p('M15 -6L55 -16Q53 -11 45 -8L17 -2Z',indigo)
        p('M15 0L48 -5Q47 0 42 0L17 4Z',indigo)
        p('M15 5L38 3Q35 8 30 8L16 9Z',indigo)
        end()
    e(104,55,17,17,'f5ba63',indigo,4)
    dot(104,55,5,indigo)
    for i in range(4):
        t=pi*i/4
        ln(104-16*cos(t),55-16*sin(t),104+16*cos(t),55+16*sin(t),indigo,1.75)
    e(159,72,30,30,None,red,3,.84)
    e(159,72,25,25,None,red,1,.84)
    l('M140 75L176 63 M143 82L178 70 M146 86L180 75',red,2,.81)
    e(69,83,7,6,'6f341e','f6c468',1.35)
    e(69,84,5.8,4.7,'a35e34')
    end()

def coffee():
    block(1343,816)
    grad('china',['bc733c','ffe191','ffeab4','ebc389','ba8c66','604659','423348','1b233e','3f4962'],'h',[0,.018,.16,.35,.51,.62,.73,.93,1])
    grad('rimlight',['dfae5d','fff2bc','dfbb82','836052','27344a'],'h',[0,.08,.33,.66,1])
    grad('brew',['221528','41212a','6d3120','ad5831'],'v',[0,.45,.87,1])
    # Oval saucer following the same downward viewing angle as the lamp foot.
    halo(60,12,246,50,'1d0e20',.86)
    e(38,20,139,26,'1d1221',a=.79)
    p('M-117 -6Q-107 36 2 34Q101 35 117 -5Z','@china','1b1624',1.9)
    e(0,-5,117,25.5,'@rimlight','362032',1.6)
    e(0,-6,111,23,None,'b6753f',2)
    e(0,-6,85,16.7,'513744','f7c274',1.3)
    e(6,-5,73,16,'271f30')
    l('M-112 -10Q-101 13 -39 15','ffe89f',2.6)
    l('M-99 10Q-48 26 60 16','fcd68d',1.56,.79)
    # Porcelain handle with a dark recess
    p('M57 -78Q101 -109 107 -76C114 -45 64 -23 43 -28L44 -41Q90 -42 94 -72Q94 -93 64 -60Z','@china','14172a',2.5)
    l('M71 -84C126 -109 115 -41 60 -34','ab7a4b',3.3)
    l('M68 -84Q108 -100 107 -72','f7d28d',2.1)
    # A narrow foot and a rounded, deep cup
    e(0,-8,41,9,'c4894d','3f2231',2.6)
    b(-41,-20,82,14,'@rimlight',3)
    p('M-72 -97C-69 -46 -55 -7 0 -10Q67 -8 72 -97Z','@china','341f2f',1.9)
    l('M-65 -51Q-36 -35 -11 -44','ffecbd',1.17,.59)
    p('M-70 -86Q2 -62 70 -86L69 -77Q0 -53 -68 -77Z','14283c')
    l('M-68 -87Q0 -62 68 -87','e5b063',2.13)
    l('M-68 -76Q0 -53 68 -76','976238',2.4)
    l('M-66 -73Q0 -50 66 -73','f7c465',1.82,.81)
    p('M-59 -65Q-56 -38 -32 -23L-28 -21Q-46 -44 -47 -62Z','fff2c0',a=.55)
    l('M-37 -14Q2 2 37 -14','d29857',2)
    e(0,-97,72,14.5,'@rimlight','482435',2)
    e(0,-97,69,13,'9b6038','f9d578',2.1)
    e(0,-95,65,10,'@brew','4c251e',1.4)
    l('M-62 -95Q-39 -82 30 -88','c27137',1.54,.9)
    e(-40,-99,10,1.6,'bc774a',a=.73)
    e(-45,-100,8,1.11,'e8ab5a',a=.68)
    sparkle(-57,-88,5.7,'fff2ad')
    # Steam from the coffee, thinning into the reflected light.
    grad('steam',[('e7ebdc',0),('e7ebdc',.26),('efc996',.43),('fff4d1',.08)],'v',[0,.35,.78,1])
    p('M-3 -101C-18 -130 29 -160 5 -194C-23 -234 -57 -249 -24 -297C-43 -258 -13 -243 10 -219C55 -163 -12 -145 -3 -101Z','@steam')
    p('M17 -101C5 -117 56 -159 43 -181Q69 -156 42 -129Q26 -113 17 -101Z','@steam',a=.82)
    p('M-16 -107C-32 -139 -9 -150 -13 -179C-28 -155 -45 -130 -16 -107Z','@steam',a=.66)
    end()

def sheets():
    defs.clear()
    scene.clear()
    glows.clear()
    sky()
    hills()
    river()
    town()
    bank()
    divide=len(scene)
    glass()
    frame()
    curtains()
    table()
    lamp()
    ticket()
    coffee()
    book()
    pen()
    return scene[:divide],scene[divide:]

def press(img):
    """A fixed sheet of flecked paper under slightly misregistered layers of ink.
    Apply the same texture and vignette to both plates in registered coordinates.
    Process strips to bound peak memory on smaller computers.
    """
    rng=np.random.default_rng(49287)
    out=Image.new('RGBA',img.size)
    w,h=img.size
    scale=w/1800
    mesh0=np.clip(127+rng.standard_normal((117,195),dtype=np.float32)*46,0,255).astype('uint8')
    mesh1=np.clip(127+rng.standard_normal((643,1072),dtype=np.float32)*43,0,255).astype('uint8')
    rough=Image.fromarray(mesh0).resize((w,h),Image.Resampling.BICUBIC)
    tooth=Image.fromarray(mesh1).resize((w,h),Image.Resampling.BICUBIC)
    x=np.arange(w,dtype=np.float32)[None,:]/scale
    xx=(x/900-1)**2
    screen_x=x*(2*pi/3.65)
    for i in range(0,h,112):
        n=min(i+112,h)
        box=(0,i,w,n)
        a=np.array(img.crop(box),dtype=np.float32)
        rgb=a[:,:,:3]
        y=np.arange(i,n,dtype=np.float32)[:,None]/scale
        yy=(y/540-1)**2
        # The red and blue plates differ by less than a single printer's dot.
        if scale>1.45:
            mask=(a[:,1:,3]>.999*255)&(a[:,:-1,3]>.999*255)
            rgb[:,1:,0]+=(rgb[:,:-1,0]-rgb[:,1:,0])*(mask*.31)
            rgb[:,:-1,2]+=(rgb[:,1:,2]-rgb[:,:-1,2])*(mask*.25)
        grain=(np.asarray(rough.crop(box),dtype=np.float32)-127)/46
        fiber=(np.asarray(tooth.crop(box),dtype=np.float32)-127)/43
        dots=rng.standard_normal(grain.shape,dtype=np.float32)
        screen_y=y*(2*pi/3.65)
        screen=np.cos(screen_x*.927+screen_y*.375)*np.cos(screen_y*.927-screen_x*.375)
        luma=rgb[:,:,0]*.29+rgb[:,:,1]*.58+rgb[:,:,2]*.13
        mids=np.maximum(0,1-((luma-121)/126)**2)
        vignette=(.108*xx+.029*yy+.060*xx*yy)
        ink=((grain*2.35+fiber*5.75+dots*8.45+screen*6.35)*(.49+.55*mids))
        # Bright paper exposed by pinholes and a few dark grain clusters.
        ink+=np.maximum(0,dots-2.15)**1.2*22
        ink-=np.maximum(0,-fiber-1.8)**1.25*11
        eq=1-vignette
        rgb[:,:,0]=rgb[:,:,0]*eq*1.018+ink+1.55
        rgb[:,:,1]=rgb[:,:,1]*eq*.999+ink*.95+.5
        rgb[:,:,2]=rgb[:,:,2]*eq*.987+ink*.85+1.8
        out.paste(Image.fromarray(np.clip(a+.5,0,255).astype(np.uint8)),(0,i))
    return out

def render(plate,width):
    svg=vector(plate,width)
    data=resvg_py.svg_to_bytes(svg_string=svg,skip_system_fonts=True,shape_rendering='geometric_precision')
    with Image.open(io.BytesIO(data)) as im:
        clean=im.convert('RGBA')
    return press(clean)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--preview',action='store_true',help='Render a quick proof to draft.png')
    parser.add_argument('--svg',action='store_true',help='Keep the untextured vector master')
    args=parser.parse_args()
    back,front=sheets()
    master_width=1800 if args.preview else 4320
    if args.svg:
        (HERE/'saar-night.svg').write_text(vector(scene,master_width),encoding='utf-8')
    river_image=render(back,master_width)
    cabin_image=render(front,master_width)
    assert river_image.getchannel('A').getextrema()==(255,255)
    assert cabin_image.getpixel((980*master_width//1800,200*master_width//1800))[3]<5
    poster=Image.alpha_composite(river_image,cabin_image).convert('RGB')
    if args.preview:
        poster.save(HERE/'draft.png')
        poster.crop((596,0,1204,1080)).resize((390,693),Image.Resampling.LANCZOS).save(HERE/'crop.png')
        return
    for element,name in [(river_image,'river'),(cabin_image,'cabin'),(poster,'night')]:
        dest=HERE/f'saar-{name}.webp'
        element.resize((2400,1440),Image.Resampling.LANCZOS).save(dest,quality=90,method=6)
        print(f'{dest.name}   {dest.stat().st_size:,} bytes',flush=True)
    poster.save(HERE/'saar-night.png',compress_level=6)

if __name__=='__main__':
    main()
