from pathlib import Path
import json,re,html,math
from math import gcd
from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.units import mm
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import SimpleDocTemplate,Paragraph,Spacer,Table,TableStyle,PageBreak,KeepTogether,Flowable
from reportlab.pdfgen import canvas
from reportlab.graphics.shapes import Drawing,Rect,Line,Circle,String,Polygon
from xml.sax.saxutils import escape
p=Path(__file__).parent
for name,f in [('Sans','DejaVuSans.ttf'),('SansB','DejaVuSans-Bold.ttf'),('Mono','DejaVuSansMono.ttf')]:
 pdfmetrics.registerFont(TTFont(name,'/usr/share/fonts/truetype/dejavu/'+f))
pdfmetrics.registerFontFamily('Sans',normal='Sans',bold='SansB',italic='Sans',boldItalic='SansB')
INK=colors.HexColor('#193B3A'); ACC=colors.HexColor('#077568'); LITE=colors.HexColor('#E6F2EE'); GRAY=colors.HexColor('#566664'); GOLD=colors.HexColor('#C15D39'); WHITE=colors.white
W=172*mm
S={
 'title':ParagraphStyle('title',fontName='SansB',fontSize=33,leading=39,textColor=INK,spaceAfter=12),
 'sub':ParagraphStyle('sub',fontName='Sans',fontSize=16,leading=23,textColor=ACC,spaceAfter=11),
 'part':ParagraphStyle('part',fontName='SansB',fontSize=10.4,leading=15,textColor=ACC,spaceAfter=6),
 'head':ParagraphStyle('head',fontName='SansB',fontSize=18.5,leading=23,textColor=INK,spaceAfter=11),
 'body':ParagraphStyle('body',fontName='Sans',fontSize=11.0,leading=15.4,textColor=INK,spaceAfter=7.0),
 'eq':ParagraphStyle('eq',fontName='SansB',fontSize=10.8,leading=15.3,textColor=INK),
 'small':ParagraphStyle('small',fontName='Sans',fontSize=8,leading=11,textColor=GRAY,spaceAfter=2,splitLongWords=True),
 'table':ParagraphStyle('table',fontName='Sans',fontSize=9.6,leading=12.8,textColor=INK),
 'mat':ParagraphStyle('mat',fontName='Sans',fontSize=9.0,leading=10.4,textColor=INK),
 'toc':ParagraphStyle('toc',fontName='Sans',fontSize=9.1,leading=10.6,textColor=INK,spaceAfter=1.8),
 'code':ParagraphStyle('code',fontName='Mono',fontSize=8.5,leading=12,textColor=INK),
}
def esc(t): return html.escape(str(t))
def P(t,k='body'): return Paragraph(esc(t),S[k])
def PP(t,k='body'): return Paragraph(t,S[k])
def eq(txt):
 t=Table([[P(txt,'eq')]], colWidths=[W]); t.setStyle(TableStyle([('BACKGROUND',(0,0),(-1,-1),LITE),('LINEBEFORE',(0,0),(0,0),2,ACC),('LEFTPADDING',(0,0),(-1,-1),10),('TOPPADDING',(0,0),(-1,-1),7),('BOTTOMPADDING',(0,0),(-1,-1),7)]));return t
def tab(rows):
 n=len(rows[0])
 if n==7: widths=[W*.1]+[W*.15]*6
 elif n==5: widths=[W*.2]*5
 elif n==4: widths=[W*.14,W*.20,W*.20,W*.46] if len(rows[0][-1])>9 else [W/4]*4
 elif n==3: widths=[W*.29,W*.36,W*.35]
 elif n==2: widths=[W*.45,W*.55]
 else: widths=[W/n]*n
 tbl=Table([[P(c.strip(),'table') for c in r] for r in rows],colWidths=widths,repeatRows=1,hAlign='LEFT')
 tbl.setStyle(TableStyle([('BACKGROUND',(0,0),(-1,0),colors.HexColor('#CFE6DF')),('ROWBACKGROUNDS',(0,1),(-1,-1),[WHITE,colors.HexColor('#F4F7F6')]),('LINEBELOW',(0,0),(-1,0),.7,ACC),('VALIGN',(0,0),(-1,-1),'TOP'),('TOPPADDING',(0,0),(-1,-1),3.7),('BOTTOMPADDING',(0,0),(-1,-1),3.7)]))
 return tbl
def matrix(line):
 label,data=line.split('|',1); rows=[r.split(',') for r in data.split(';')]
 tbl=Table([[P(label,'eq')]+[P(c,'mat') for c in row] if i==0 else [P('','mat')]+[P(c,'mat') for c in row] for i,row in enumerate(rows)],colWidths=[W*.39]+[W*.1525]*4,hAlign='LEFT')
 tbl.setStyle(TableStyle([('BACKGROUND',(1,0),(-1,-1),LITE),('TOPPADDING',(0,0),(-1,-1),1.2),('BOTTOMPADDING',(0,0),(-1,-1),1.2),('BOX',(1,0),(-1,-1),.7,ACC),('VALIGN',(0,0),(-1,-1),'MIDDLE')]))
 return tbl
def lab(d,x,y,txt,size=9,col=INK,anchor='middle',bold=False):
 d.add(String(x,y,str(txt),fontName='SansB' if bold else 'Sans',fontSize=size,fillColor=col,textAnchor=anchor))
def line(d,x1,y1,x2,y2,col=ACC,sw=1.2):
 d.add(Line(x1,y1,x2,y2,strokeColor=col,strokeWidth=sw))
def arrow(d,x1,y1,x2,y2,col=ACC):
 line(d,x1,y1,x2,y2,col);a=math.atan2(y2-y1,x2-x1)
 d.add(Polygon([x2,y2,x2-6*math.cos(a-.45),y2-6*math.sin(a-.45),x2-6*math.cos(a+.45),y2-6*math.sin(a+.45)],strokeColor=col,fillColor=col))
def box(d,x,y,w,h,t,fill=LITE):
 d.add(Rect(x,y,w,h,rx=4,ry=4,fillColor=fill,strokeColor=ACC,strokeWidth=.7))
 lab(d,x+w/2,y+h/2-3,t,size=9,bold=True)
def diagram(kind):
 if kind=='fiber':
  d=Drawing(W,145);cx=W/2;box(d,cx-45,112,90,25,'M=30, r=19')
  for i,x in enumerate([37+i*(W-74)/6 for i in range(7)]):
   val=19+30*i;color=GOLD if i==1 else ACC
   arrow(d,cx,112,x,62,color);d.add(Circle(x,50,12,fillColor=colors.HexColor('#F5D6C7') if i==1 else LITE,strokeColor=color));lab(d,x,47,val,8,color,bold=True)
   lab(d,x,25,'m='+str(i),8)
  lab(d,W/2,5,'49 = 7·7 odchází; šest kopií drží tutéž původní adresu.',8,GRAY)
 elif kind=='phase':
  d=Drawing(W,180)
  for k,cx in [(2,W*.25),(4,W*.75)]:
   cy=97; R=50
   d.add(Circle(cx,cy,R,strokeColor=GRAY,fillColor=None))
   for j in range(4*k):
    a=math.pi/2-2*math.pi*j/(4*k);x=cx+R*math.cos(a);y=cy+R*math.sin(a);new=gcd(k,j)==1;color=GOLD if new else ACC
    d.add(Circle(x,y,5,fillColor=color,strokeColor=None));lab(d,cx+(R+17)*math.cos(a),cy+(R+17)*math.sin(a)-3,j,8,color)
   lab(d,cx,15,f'k={k} · {4*k} adres',9,bold=True)
  arrow(d,W*.43,97,W*.57,97);lab(d,W/2,108,'j → 2j',8)
  lab(d,W/2,2,'zelená: děděné, terakota: nové (nesoudělné s k)',8,GRAY)
 elif kind=='residue':
  d=Drawing(W,150);x0=32;y0=68;dx=(W-61)/30;R=lambda n:30*sum(gcd(i,30)==1 for i in range(1,n+1))-8*n
  line(d,x0,y0,W-15,y0,GRAY);line(d,x0,10,x0,136,GRAY)
  for i in range(30):
   x=x0+i*dx;xn=x+dx; y=y0+R(i)*1.5;yn=y0+R(i+1)*1.5
   line(d,x,y,xn,yn,ACC if gcd(i+1,30)==1 else GRAY,1.3)
   d.add(Circle(x,y,1.7,fillColor=ACC,strokeColor=None))
  for i in [0,5,10,15,20,25,30]:lab(d,x0+i*dx,4,i,8)
  lab(d,x0,140,'R₃₀(X)',9,ACC,anchor='start',bold=True);lab(d,W-15,4,'X',8,anchor='end')
 elif kind=='clock':
  d=Drawing(W,168);xs=[35+i*(W-70)/11 for i in range(12)]
  for i,x in enumerate(xs):
   d.add(Circle(x,137,10,fillColor=LITE,strokeColor=ACC));lab(d,x,134,i,7)
   dst= W*(i%3+1)/4;arrow(d,x,126,dst,55,colors.HexColor(['#156B62','#9C5242','#667EA2'][i%3]))
  for i in range(3):box(d,W*(i+1)/4-27,24,54,30,f'Fáze {i}')
  lab(d,W/2,5,'12 pozic → 3 fáze, čtyři předobrazy v každé třídě.',8,GRAY)
 elif kind=='planes':
  d=Drawing(W,155)
  for i,(x,a) in enumerate([(W*.19,'xy'),(W*.5,'yz'),(W*.81,'zx')]):
   d.add(Circle(x,82,42,strokeColor=ACC,fillColor=LITE,strokeWidth=1.2));lab(d,x,86,a,18,bold=True);lab(d,x,67,'+ / −',11,GRAY)
  arrow(d,W*.29,115,W*.4,115);arrow(d,W*.6,115,W*.71,115);line(d,W*.81,39,W*.81,16);arrow(d,W*.81,16,W*.19,16);line(d,W*.19,16,W*.19,39)
  lab(d,W/2,1,'Jedna cyklická permutace S, tři dvojice orientací.',8,GRAY)
 elif kind=='energy':
  d=Drawing(W,126);box(d,W*.5-77,92,154,26,'úplná událost 14 712')
  for x,label in [(W*.28,'geometrie 14 688'),(W*.72,'fáze 24')]:
   arrow(d,W*.5,92,x,60);box(d,x-66,31,132,28,label)
  lab(d,W/2,8,'Smíšený skalární součin = 0.',9,ACC,bold=True)
 elif kind=='transfer':
  d=Drawing(W,136);box(d,18,65,155,40,'t = 1/H');box(d,W-173,65,155,40,'u = H·3/544')
  arrow(d,173,92,W-173,92);arrow(d,W-173,77,173,77);lab(d,W/2,111,'Φ(z) = 3/(544z)',10,bold=True);lab(d,W/2,38,'t·u = 3/544',14,ACC,bold=True);lab(d,W/2,12,'Φ(Φ(z)) = z, pro z ≠ 0',9)
 elif kind=='overview':
  d=Drawing(W,230);box(d,W/2-75,190,150,28,'Slova 0,1 → T → P')
  arrow(d,W/2,190,W*.27,155);arrow(d,W/2,190,W*.73,155)
  for x,labels in [(W*.27,['N(n), řád a gcd','Prvočíselné vrstvy','Rezidua a inverze','Dvě třídy, čtyři fáze']),(W*.73,['Směrové vložky B','Komutátory a Gram','14 712 → 408 → H','α⁻¹, μ, invariant'])]:
   for i,t in enumerate(labels):
    y=130-i*33;box(d,x-85,y,170,24,t)
    if i<3:arrow(d,x,y,x,y-9)
  lab(d,W/2,5,'Společný kořen, dvě propojené konstrukční větve.',8,GRAY)
 else: raise ValueError(kind)
 return d
ref='2e92b8770ee3fa58a25d692ecf8e34eec037fbe8'
base='https://github.com/ligocky82-wq/aritmeticka-geneze/blob/'+ref+'/'
R=json.loads((p/'refs.json').read_text())
def reflinks(module,names):
 path='AritmetickaGeneze.lean' if module=='main' else ('docs/Validation.md' if module=='Validation' else 'AritmetickaGeneze/'+module+'.lean')
 pieces=[]
 for n in names.split(','):
  line=R[module][n];url=base+path+'#L'+str(line)
  pieces.append(f'<link href="{esc(url)}" color="#0A7064"><u>{esc(n)}</u></link>')
 return '<b>'+esc(module)+':</b> '+' · '.join(pieces)
doc=SimpleDocTemplate(str(p/'Aritmeticka-geneze-v0.1.pdf'),pagesize=A4,leftMargin=19*mm,rightMargin=19*mm,topMargin=18*mm,bottomMargin=19*mm,title="Aritmetická geneze – úplný konstrukční vývoj od 0 a 1",author="Marek Ligocký")
lines=(p/'monografie.txt').read_text().splitlines()
story=[Spacer(1,14*mm),P('ARITMETICKÁ GENEZE','title'),P('Úplný konstrukční vývoj od 0 a 1','sub'),P('Od jednotkových slov přes Pellovu normu, návraty a prvočíselná patra ke čtyřfázovému spektru, geometrii a společnému fyzikálnímu modelu.','body'),Spacer(1,12*mm),P('Marek Ligocký','head'),P('Nezávislý badatel · výkladová monografie v0.1 · 26. 12. 2026','part'),Spacer(1,6*mm),
P('Abstrakt','head'),P('Práce rozvíjí společné matematické jádro ve čtyřiceti navazujících krocích. Každý blok vysvětluje výchozí strukturu, provede odvození a ukáže, co nově získaný výsledek umožňuje. Výklad zahrnuje přesný modulární návrat Pellovy orbity, vznik nativního bitu, prvočíselných pater a inverzní rekonstrukci, dvojnost binomických tříd a zákon fázové asymetrie, prostorové komutátory, Gramovu bilanci, dvě racionální modelové veličiny a jejich společnou involuci. Všechny matematické části jsou svázány s konkrétními zdrojovými deklaracemi v Lean.'),
P('Zdrojová verze '+ref,'small'),PP('<link href="https://github.com/ligocky82-wq/aritmeticka-geneze/tree/'+ref+'" color="#077568"><u>Kompletní ověřený zdrojový strom Lean</u></link> · <link href="https://github.com/ligocky82-wq/aritmeticka-geneze/actions/runs/51960859392" color="#077568"><u>protokol ověření</u></link>','small'),P('Redakční a výpočetní spolupráce s AI.','small'),PageBreak(),P('Obsah','head')]
for l in lines:
 if l.startswith('# '):story.append(P(l[2:],'part'))
 elif l.startswith('## '):story.append(P(l[3:],'toc'))
part='';i=0
while i<len(lines):
 l=lines[i].strip()
 if not l:i+=1;continue
 if l.startswith('# '):part=l[2:];i+=1;continue
 if l.startswith('## '):
  story += [PageBreak(),P(part,'part'),P(l[3:],'head')]
 elif l.startswith('| '):
  rows=[]
  while i<len(lines) and lines[i].startswith('| '):rows.append(lines[i].strip().strip('|').split('|'));i+=1
  story += [tab(rows),Spacer(1,3*mm)];continue
 elif l.startswith('= '):story += [eq(l[2:]),Spacer(1,2.4*mm)]
 elif l.startswith('% '):story += [matrix(l[2:]),Spacer(1,1.3*mm)]
 elif l.startswith('~ '):story += [diagram(l[2:].strip()),Spacer(1,2.4*mm)]
 elif l.startswith('! '):story.append(P(l[2:],'code'))
 elif l.startswith('@ '):
  refs=[]
  while i<len(lines) and lines[i].startswith('@ '):
   m,n=lines[i][2:].split('|',1);refs.append(reflinks(m,n));i+=1
  story += [Spacer(1,2*mm),PP('<b>Lean · formální certifikáty</b> — '+'<br/>'.join(refs),'small')];continue
 else:story.append(P(l))
 i+=1
class NumberedCanvas(canvas.Canvas):
 def __init__(self,*args,**kwargs):super().__init__(*args,**kwargs);self.states=[]
 def showPage(self):self.states.append(dict(self.__dict__));self._startPage()
 def save(self):
  count=len(self.states)
  for state in self.states:
   self.__dict__.update(state);self.setFont('Sans',8);self.setFillColor(GRAY);self.setStrokeColor(colors.HexColor('#B1C6BF'));self.line(19*mm,15*mm,191*mm,15*mm);self.drawString(19*mm,10.5*mm,'ARITMETICKÁ GENEZE  ·  Marek Ligocký  ·  v0.1');self.drawRightString(191*mm,10.5*mm,f'{self._pageNumber} / {count}');super().showPage()
  super().save()
doc.build(story,canvasmaker=NumberedCanvas)
