import os,json,re,html
from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.enums import TA_LEFT
from reportlab.lib.units import mm
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, Table, TableStyle, PageBreak, KeepTogether
from reportlab.pdfgen import canvas
from pathlib import Path
p=Path(__file__).parent
sections=json.loads((p/'sections.json').read_text())
for name,file in [('Sans','DejaVuSans.ttf'),('SansB','DejaVuSans-Bold.ttf'),('Serif','DejaVuSerif.ttf')]:
    pdfmetrics.registerFont(TTFont(name,'/usr/share/fonts/truetype/dejavu/'+file))
pdfmetrics.registerFontFamily('Sans',normal='Sans',bold='SansB',italic='Sans',boldItalic='SansB')
ink=colors.HexColor('#163331'); accent=colors.HexColor('#0A7064'); gray=colors.HexColor('#50605E')
S={
 'title':ParagraphStyle('title',fontName='SansB',fontSize=30,leading=36,textColor=ink,spaceAfter=12),
 'subtitle':ParagraphStyle('subtitle',fontName='Sans',fontSize=17,leading=24,textColor=accent,spaceAfter=12),
 'head':ParagraphStyle('head',fontName='SansB',fontSize=19,leading=24,textColor=ink,spaceAfter=11),
 'body':ParagraphStyle('body',fontName='Sans',fontSize=10.4,leading=14.9,textColor=ink,spaceAfter=9),
 'small':ParagraphStyle('small',fontName='Sans',fontSize=8.2,leading=11.2,textColor=gray,spaceAfter=3),
 'tag':ParagraphStyle('tag',fontName='SansB',fontSize=9,leading=12,textColor=accent,spaceAfter=6),
 'table':ParagraphStyle('table',fontName='Sans',fontSize=9.0,leading=12,textColor=ink),
}
def esc(t): return html.escape(str(t))
def para(t,style='body'): return Paragraph(esc(t),S[style])
def link(t,url): return Paragraph('<link href="'+esc(url)+'" color="#0A7064"><u>'+esc(t)+'</u></link>',S['small'])
ref="2e92b8770ee3fa58a25d692ecf8e34eec037fbe8"
base='https://github.com/ligocky82-wq/aritmeticka-geneze/blob/'+ref+'/'
run='https://github.com/ligocky82-wq/aritmeticka-geneze/actions/runs/51960859392'
w=166*mm
doc=SimpleDocTemplate(str(p/'Aritmeticka-geneze-v0.1.pdf'),pagesize=A4,leftMargin=22*mm,rightMargin=22*mm,topMargin=20*mm,bottomMargin=19*mm,title="Aritmetická geneze – od jednotkového slova k provázané aritmetice a fyzikálním modelům",author="Marek Ligocký")
story=[Spacer(1,17*mm),para('ARITMETICKÁ GENEZE','title'),para('Od jednotkového slova k provázané aritmetice, geometrii a fyzikálním modelům','subtitle'),Spacer(1,6*mm),para('Marek Ligocký · nezávislý badatel','head'),para('Výklad k formálně ověřenému korpusu · v0.1 · 26. prosince 2026','tag'),Spacer(1,5*mm),
para('Abstrakt','head'),para('Jednotný diskrétní generátor je rozvíjen od prázdného a jednotkového slova přes Pellovu orbitu, fázovou strukturu, dědění prvočíselných adres a přesný přenos reziduí. Na tentýž kořen navazuje celočíselná geometrie Knihy II, Gramova bilance úplné události a dva racionální modelové odečty konstanty jemné struktury a poměru hmotností protonu a elektronu. Eliminace společného návratového jmenovatele vede k přesné racionální involuci. Práce předkládá matematický výklad a mapu k formálním certifikátům.'),para('Ověřený zdrojový commit: '+ref,'small'),link('Úplný zdrojový strom Lean (připnutý commit)','https://github.com/ligocky82-wq/aritmeticka-geneze/tree/'+ref),link('Protokol ověřeného běhu 51960859392',run),Spacer(1,4*mm),para('Lean 4.19.0 · Mathlib 4.19.0 · 7 modulů · 2 573 vět v auditovaném jádře','tag'),para('PDF je autorský výklad konkrétních ověřených Lean deklarací. Příprava a redakční kontrola s pomocí AI.','small'),PageBreak(),para('Obsah','head')]
for i,s in enumerate(sections,1):
    story.append(para(f'{i:02d}   {s["title"]}'))
story += [Spacer(1,7*mm),para('Jak číst certifikáty','head'),para('Za každou kapitolou jsou odkazy na konkrétní deklarace ve zdrojovém commitu. Moduly jsou uvedeny v adresáři AritmetickaGeneze/; společný vstup, geometrie a fyzikální modely v AritmetickaGeneze.lean. U modelových odečtů jsou výslovně uvedeny definice a přesná referenční validace.')]
def table(rows):
    n=len(rows[0]); widths=None
    if n==7: widths=[w*.09]+[w*.1516]*6
    elif n==4: widths=[w/4]*4
    elif n==3: widths=[w*.28,w*.36,w*.36]
    elif n==2: widths=[w*.47,w*.53]
    t=Table([[para(c.strip(),'table') for c in r] for r in rows],colWidths=widths,repeatRows=1,hAlign='LEFT')
    t.setStyle(TableStyle([('BACKGROUND',(0,0),(-1,0),colors.HexColor('#DCEDE8')),('ROWBACKGROUNDS',(0,1),(-1,-1),[colors.white,colors.HexColor('#F4F7F6')]),('LINEBELOW',(0,0),(-1,0),.7,accent),('VALIGN',(0,0),(-1,-1),'TOP'),('TOPPADDING',(0,0),(-1,-1),5),('BOTTOMPADDING',(0,0),(-1,-1),5)]))
    return t
for i,s in enumerate(sections,1):
    story += [PageBreak(),para('KAPITOLA %02d' % i,'tag'),para(s['title'],'head')]
    for b in s['body'].split('\n\n'):
        if b.startswith('|'):
            rows=[[c.strip() for c in l.strip().strip('|').split('|')] for l in b.splitlines()]
            # preserve pipe in expression by body prose; tables contain no formula conditioning
            story += [table(rows),Spacer(1,3*mm)]
        else:
            story.append(para(b.replace('\n','<br/>') if False else b))
    refs=[para('FORMÁLNÍ CERTIFIKÁTY · zdrojový commit','tag')]
    for m,line,name in s['refs']:
        path='AritmetickaGeneze.lean' if m=='main' else ('docs/Validation.md' if m=='Validation' else 'AritmetickaGeneze/'+m+'.lean')
        refs.append(link(f'{path}:{line} — {name}',base+path+'#L'+str(line)))
    story.append(KeepTogether(refs))
class NumberedCanvas(canvas.Canvas):
    def __init__(self,*args,**kwargs): super().__init__(*args,**kwargs);self.states=[]
    def showPage(self):
        self.states.append(dict(self.__dict__));self._startPage()
    def save(self):
        count=len(self.states)
        for state in self.states:
            self.__dict__.update(state);self.setFont('Sans',8);self.setFillColor(gray)
            self.line(22*mm,15*mm,188*mm,15*mm)
            self.drawString(22*mm,10.5*mm,'ARITMETICKÁ GENEZE   ·   FORMÁLNÍ KORPUS 0.1')
            self.drawRightString(188*mm,10.5*mm,f'{self._pageNumber} / {count}')
            super().showPage()
        super().save()
doc.build(story,canvasmaker=NumberedCanvas)
