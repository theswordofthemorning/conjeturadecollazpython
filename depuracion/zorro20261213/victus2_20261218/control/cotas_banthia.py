"""Contraste de la aritmética de Level/Descent/Thresholds/Bounds.lean, sin usar Lean.
Frac es exacta. Los decimales impresos son aproximaciones para lectura."""
from fractions import Fraction as F
from collections import defaultdict
from math import ceil
from pathlib import Path
import re
from decimal import Decimal as D,getcontext
getcontext().prec=40
def decimal(x):return D(x.numerator)/D(x.denominator)
def tabla():
 # DP de prefijos con altura 43*impares-27*longitud estrictamente positiva.
 states={0:1}
 for n in range(1,637):
  step=defaultdict(int)
  for h,c in states.items():
   step[h+16]+=c
   if h>27:step[h-27]+=c
  states=step
  stock=sum((h+27)*c for h,c in states.items())
  price=F(2*stock,11*2**n)
  c=ceil(price*10**16)
  r=n+4
  width=33590+max(622-r,0)+max(38965186-17600*r,0)//328
  def bound(v):
   cost=width*48200*5*F(494,1000)*v
   return 1-(F(1208,1000)+cost)/F(43152,10)
  yield r,(c,width,bound(price),bound(F(c,10**16)))
def check():
 a=dict(tabla())
 import sys
 if len(sys.argv)!=2: raise SystemExit("Indicar el directorio de fuentes de Banthia")
 path=Path(sys.argv[1])/"Level/Descent/Thresholds"
 src=(path/'Bounds.lean').read_text()
 stock={int(r):int(c) for r,c in re.findall(r'theorem stock_(\d+) : price 27 43 \d+ ≤ (\d+) / 10 \^ 16',src+(path/'Numbers.lean').read_text())}
 improved={int(r):F(int(u),int(v)) for r,u,v in re.findall(r'theorem improved_(\d+) : Fraction \d+ \((\d+) / (\d+)\)',src)}
 assert len(improved)==len(stock)==9
 print('R   techo(price*10^16)   ancho    % de Lean    % fórmula con techo   % fórmula exacta')
 for r,p in improved.items():
  c,w,b,z=a[r]
  assert c==stock[r] and p<z<=b,(r,c,stock[r],p,z,b)
  print(f'{r:3d} {c:20d} {w:8d} {decimal(100*p):12.6f} {decimal(100*z):16.10f} {decimal(100*b):17.10f}')
 for r in (553,564,565):
  print('R',r,'fórmula con price exacto, %',decimal(100*a[r][2]))
 print('Primer R que supera 99.9% con esta fórmula (16..640):',min(r for r in a if r>=16 and a[r][2]>F(999,1000)))
 print('Dígitos de 2^565,2^640',len(str(2**565)),len(str(2**640)))
 print('La aritmética anterior usa los lemas de Banthia como premisas. No es una enumeración de órbitas.')
if __name__=='__main__':check()
