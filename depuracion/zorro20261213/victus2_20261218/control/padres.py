"""Comparación simbólica de objetivos de primera llegada para 6800 progresiones."""
import argparse
from collections import Counter
import csv,io
from pathlib import Path

BASE=Path(__file__).resolve().parents[1]
R=589824

def exigir(b):
    if not b: raise ValueError('El control de progresiones no coincide')


def trayecto(r):
    # En la fecha j se representa a*T + b para todo parámetro T >= 0.
    a,b,w=R,r,0
    for j in range(17):
        yield j,b,a,w
        if j==16: break
        exigir(a%2==0 and a%3==0)
        imp=b%2
        a,b=a*(1+2*imp)//2,(b*(1+2*imp)+imp)//2
        w+=imp
        exigir(a*2**(j+1)==R*3**w and a>R and b>r)


def calcular():
    vals=[int(z.split()[0]) for z in (BASE.parent/'padres_tres_20261215.txt').read_text().splitlines()]
    exigir(len(vals)==6800 and vals==sorted(set(vals)) and vals[2452]==212383)
    buf=io.StringIO()
    w=csv.writer(buf,lineterminator='\n')
    w.writerow(['indice','r','r_mod24','r_mod3','primera_entrada_en_m_positiva',
        'fecha_simple','b_simple','a_simple','fecha_minima','b_minimo','a_minimo','impares',
        'x16','pendiente16','impares16','pasos_T_base_a_uno','pasos_C_base_a_uno'])
    cont=Counter()
    for j,r in enumerate(vals,1):
        exigir(1<r<R and r%2 and r%3!=2)
        t=list(trayecto(r))
        validos=[(i,b,a,k) for i,b,a,k in t if b%3]
        exigir(all(a%3==0 for _,_,a,_ in t))
        i,b,a,k=min(validos,key=lambda z:(z[1],z[2]))
        exigir(all(a<=c and b<=d for _,d,c,_ in validos))
        u,v,s,_=validos[0]
        exigir(u==(0 if r%3 else 1) and b>=r and a>=R)
        cont[i,a]+=1
        z=r
        simple=clasico=0
        while z!=1:
            exigir(simple<1024)
            simple+=1
            clasico+=1+z%2
            z=(3*z+1)//2 if z%2 else z//2
        w.writerow([j,r,r%24,r%3,'sí' if r%3 else 'no',u,v,s,i,b,a,k,*t[16][1:],simple,clasico])
        if j==2453: print('Padre 2453',t[16], 'T a uno',simple,'C a uno',clasico)
    print('Total',len(vals),'módulo 3',dict(Counter(r%3 for r in vals)))
    print('Módulo 24',dict(Counter(r%24 for r in vals)))
    print('Pares fecha y pendiente mínima',sorted(cont.items()))
    print('Mejoran sobre la primera unidad',sum(c for (j,_),c in cont.items() if j>1))
    print('El mínimo se refiere sólo a los 17 sitios de fecha 0 a 16.')
    return buf.getvalue().encode()

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--comprobar',action='store_true')
    p.add_argument('--salida',type=Path,required=True)
    a=p.parse_args()
    data=calcular()
    if a.comprobar: exigir(data==a.salida.read_bytes())
    else: a.salida.write_bytes(data)
