"""Codex B. Un solo conjunto de columnas para todos los finales de vuelta en 17."""
from fractions import Fraction as F
from collections import Counter, defaultdict
from csv import writer
from pathlib import Path
from argparse import ArgumentParser

PADRES = [131055,327663,393199,524271,589807]


def vetos(q,D):
    # En cada paso hacia atrás se pasa de (2^t W - c)/3^p
    # al doble o al doble menos uno dividido por tres.
    def sigue(t,p,c):
        if 3**p>2**(t+q):
            yield p,c*pow(2,-t,3**p)%3**p
        elif p<D and 3**D>2**(t+D-p+q):
            yield from sigue(t+1,p,c*2)
            yield from sigue(t+1,p+1,c*2+3**p)
    yield from sigue(0,0,0)


def cola(q,D,L):
    # r es c / 2^t modulo 9. Se estabiliza tras dos impares.
    vigentes={(0,0):1}
    antes=Counter()
    despues=Counter()
    for t in range(1,L+1):
        siguientes=defaultdict(int)
        inv=pow(2,-t,9)
        for (p,r),num in vigentes.items():
            for h,x in [(p,r),(p+1,(r+(1 if p==0 else 3 if p==1 else 0)*inv)%9)]:
                if 3**h>2**(t+q):
                    if h<=D:antes[h]+=num
                    else:despues[h,x]+=num
                else:
                    siguientes[h,x]+=num
        vigentes=siguientes
    saldo=[F() for i in range(9)]
    for (p,r),num in despues.items():saldo[r]+=F(num,3**p)
    margen = F()
    for (p,r),num in vigentes.items():
        g=F(num*3**p,4**(L+q))
        if p<2:margen+=g
        else:saldo[r]+=g
    assert sum(saldo)+margen+sum(F(n,3**p) for p,n in antes.items())<=F(1,4**q)
    return antes,saldo,margen


def analizar(op):
    D,Q,L=op.tritos,op.corte,op.pasos
    assert D>=2 and 3**D<2**(Q+1+D) and 3**D<2**L
    grupos=defaultdict(list)
    for f in op.datos.read_text().splitlines():
        q,b,h=map(int,f.split())
        assert h<=22 and q<=Q and 17<=b<18*2**q and b%2==1
        grupos[q].append(b)
    N=3**D
    veto=bytearray(N)
    perdida=[F(9,2**Q) for i in range(9)]
    with (op.salida/'capas.csv').open('w',newline='') as f:
        tabla=writer(f,lineterminator='\n')
        tabla.writerow('q b_impares primeras nuevas acumuladas'.split())
        for q in range(Q+1):
            antes,despues,margen=cola(q,D,L)
            formas=list(vetos(q,D))
            assert Counter(p for p,r in formas)==antes
            b0=veto.count(1)
            for p,r in formas:
                total=bytes([1])*(N//3**p)
                inv=pow(2,-q,3**p)
                for b in grupos[q]:
                    veto[(r+b)*inv%(3**p)::3**p]=total
            b1=veto.count(1)
            tabla.writerow([q,len(grupos[q]),len(formas),b1-b0,b1])
            clases=Counter(b%9 for b in grupos[q])
            for a in range(9):
                for b,n in clases.items():
                    perdida[a]+=9*n*(despues[(2**q*(a+17)-b)%9]+margen)
    (op.salida/'vetos').write_bytes(veto)
    with (op.salida/'cotas.csv').open('w',newline='') as f:
        tabla=writer(f,lineterminator='\n')
        tabla.writerow('padre x_mod9 descartados total piso12 techo12 columnas_b14'.split())
        for r in PADRES:
            a=r%9
            z=(a+17)%9
            malas=veto[z::9].count(1)
            sup=1-F(9*malas,N)
            inf=sup-perdida[a]-F(1,10**10)
            piso=int(inf*10**12)
            techo=int(sup*10**12)+1
            n=(3**14*piso)//10**12+1
            assert 0<piso<techo<10**12
            fila=[r,a,malas,N//9,piso,techo,n]
            tabla.writerow(fila)
            print(*fila,flush=True)
        for a in (2,4,5,8):
            assert all(veto[(a+17)%9::9])


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for t in ['tritos','corte','pasos']:
        p.add_argument('--'+t,type=int,required=True)
    for t in ['datos','salida']:
        p.add_argument('--'+t,type=Path,required=True)
    if not __debug__:
        p.error('se necesitan comprobaciones')
    analizar(p.parse_args())
