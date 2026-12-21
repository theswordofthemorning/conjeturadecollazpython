"""Codex B. Reconstruye los 6800 padres en 15 niveles y compara con F4-307."""
from argparse import ArgumentParser
from csv import DictReader,writer
from decimal import Decimal,getcontext
from hashlib import sha256
from itertools import zip_longest
from pathlib import Path
import sys

getcontext().prec=48
PESADOS=(65535,262143,327679,458751,524287)

def leer(p):
    with p.open() as f:
        for v in DictReader(f):
            yield {k:int(t) for k,t in v.items()}

def guardar(p,cabecera,datos):
    with p.open("w",newline="") as f:
        w=writer(f,lineterminator="\n")
        w.writerow(cabecera.split())
        w.writerows(datos)

def producto(u,l,r,c,d,e):
    assert max(l,r)<=u<=l+r and 0<=e<=min(c,d)
    v=(u-l)*c+(u-r)*d+(r+l-u)*(c+d-e)
    assert v==u*e+r*(c-e)+l*(d-e)
    return v

def controlar_sumas(op):
    sys.path.insert(0,str(op.control.resolve()))
    from saldoCasas import restringida
    d,s=op.datos,op.salida
    padres=[int(a.split()[0]) for a in op.padres.read_text().splitlines()]
    rde={(r%65536,r%9):r for r in padres}
    assert len(padres)==len(rde)==6800 and set(r for r in padres if r%65536==65535)==set(PESADOS)
    assert len(set(r%9 for r in PESADOS))==5
    abiertas={r:[0]*15 for r in padres}
    for v in leer(op.peso):
        r,b,n=v['padre'],v['b'],v['despues']
        assert r in PESADOS and not abiertas[r][b]
        abiertas[r][b]=n
    # No reducir las ternas. Se aplica cada columna a su propio prefijo.
    claves={}
    with (op.firmas/'claves').open() as f:
        for linea in f:
            x,k=map(int,linea.split())
            assert x not in claves
            claves[x]=k
    n=max(claves.values())+1
    assert len(set(claves.values()))==n
    signos=[]
    netos=set()
    with (d/'prefijos').open() as f:
        for linea in f:
            a,u,l,r=map(int,linea.split())
            assert 0<u<=1<<(389-op.fecha) and 0<=min(l,r)<=max(l,r)<=u<=l+r
            assert a in claves and a not in netos
            signos.append((a%65536,claves[a],u,l,r))
            netos.add(a)
    print('Prefijos con saldo y firmas antiguas',len(netos),len(claves),n,flush=True)
    with (op.firmas/'ta').open() as f:
        for padre in PESADOS:
            columnas=[tuple(map(int,next(f).split())) for _ in range(n)]
            assert all(len(c)==45 for c in columnas)
            for cab,k,u,l,r in signos:
                t=abiertas[rde[cab,padre%9]]
                c=columnas[k]
                for b in range(15):
                    t[b]+=producto(u,l,r,*c[3*b:3*b+3])
        assert not f.read()
    ajustes=[]
    for v in leer(d/'mixtas.csv'):
        r,b0,t,j,x,a,u,l,dr=v.values()
        assert x%2**op.fecha==a
        if a not in netos:
            continue
        for b in range(b0,15):
            c=restringida(r,b0,t,a,b,op.fecha)
            cuanto=producto(u,l,dr,*c)
            abiertas[r][b]-=cuanto
            ajustes.append((r,b0,t,a,b,*c,cuanto))
    guardar(s/'ajustes.csv','padre n t prefijo nivel cl cr clr descontar',ajustes)
    guardar(s/'detalle','padre nivel abiertas',
            ((r,b,v) for r,t in sorted(abiertas.items()) for b,v in enumerate(t)))
    if op.original:
        inter={l.split()[1]:l.split()[0] for l in (op.evidencia/'casas/huellas.sha256').read_text().splitlines()}
        for k in ('prefijos','mixtas.csv','ajustes.csv','detalle','claves','ta'):
            assert sha256((s/k).read_bytes()).hexdigest()==inter[f'casas{op.fecha}/'+k],k
        print('Coincidencia exacta con las huellas de Astra')
    referencia=op.previo if op.previo else s/'detalle'
    base={(v['padre'],v['nivel']):v['abiertas'] for v in leer(referencia)}
    assert len(base)==102000
    fichero=op.evidencia/'casas/union.csv'
    if op.fecha==16 and op.original:
        fichero=op.evidencia/'nuevas/union.csv'
    resumen={v['cifras']:v for v in leer(fichero)}
    finales=[]
    for b in range(15):
        den=3**b<<373
        antes={r:base[r,b] for r in padres}
        despues={r:t[b] for r,t in abiertas.items()}
        z=resumen[b]
        assert z['denominador']==den and z['abiertas']==max(antes.values()) and z['suma']==sum(antes.values())
        assert all(0<n<=antes[r] and (not b or n<=3*abiertas[r][b-1]) for r,n in despues.items())
        m=max(despues.values())
        peor=min(r for r in despues if despues[r]==m)
        total=sum(despues.values())
        ganados=sum(n<antes[r] for r,n in despues.items())
        superan=sum(n*10**7<den for n in despues.values())
        nuevos=[r for r,v in despues.items() if v*10**7<den<=antes[r]*10**7]
        assert z['superan']+len(nuevos)==superan
        piso,media=((den-m)*10**14//den,(6800*den-total)*10**14//(6800*den))
        assert piso*den<(den-m)*10**14 and media*6800*den<(6800*den-total)*10**14
        finales.append((b,peor,m,den,total,z['abiertas']-m,z['suma']-total,piso,media,ganados,len(despues),superan))
        if b in (0,14) or nuevos:
            print('nivel',b,'peor',peor,'abiertas/10^9',f'{Decimal(m)*10**9/den:.12f}',
                  'piso',Decimal(piso)/10**12,'media',Decimal(media)/10**12,
                  'mejoran',ganados,'superan',superan,'nuevos',sorted(nuevos))
    guardar(s/'union.csv',' '.join(resumen[0]),finales)
    for r in PESADOS:
        print(r,'nivel 14, anterior, ahora, ganancia por mil millones',
              *(f'{Decimal(n)*10**9/(3**14<<373):.12f}' for n in
                (base[r,14],abiertas[r][14],base[r,14]-abiertas[r][14])))
    print('sha256 del detalle',sha256((s/'detalle').read_bytes()).hexdigest())

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for n in ('control','datos','salida','firmas','padres','peso','evidencia'):
        p.add_argument('--'+n,type=Path,required=True)
    p.add_argument('--fecha',type=int,default=23)
    p.add_argument('--previo',type=Path)
    p.add_argument('--original',action='store_true')
    if not __debug__:
        p.error("Se necesitan comprobaciones activas")
    controlar_sumas(p.parse_args())
