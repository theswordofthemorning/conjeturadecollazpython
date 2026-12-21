"""Codex B. Conserva por padre y nivel el mejor certificado entero disponible."""
from argparse import ArgumentParser
from csv import DictReader, writer
from decimal import Decimal, getcontext
from hashlib import sha256
from pathlib import Path
getcontext().prec=50

def leer(p):
    with p.open() as f:
        for v in DictReader(f):
            yield {k:int(t) for k,t in v.items()}

def escribir(p,titulo,datos):
    with p.open('w',newline='') as f:
        o=writer(f,lineterminator='\n')
        o.writerow(titulo.split())
        o.writerows(datos)

def hacer(op):
    base={(v['padre'],v['nivel']):v['abiertas'] for v in leer(op.previo)}
    a={(v['padre'],v['nivel']):v for v in leer(op.columnas) if v['fijos']==0}
    assert len(base)==102000 and base.keys()==a.keys()
    padres=sorted({r for r,b in base})
    assert len(padres)==6800
    breve={}
    for linea in op.breve.read_text().splitlines():
        h,w,m,q,n,l,d=map(int,linea.split())
        assert n==l>0 and not d and w>=14 and m in (1,3)
        assert 0<q<=2**18 and h not in breve
        breve[h]=n
    assert len(breve)==10 and 65535 not in breve
    listado,filas,totales=[],[],[]
    actual={}
    for b in range(15):
        den=3**b<<373
        nmejora=0
        nuevas=[]
        for r in padres:
            h=r%65536
            anterior=base[r,b]
            saldo=anterior
            if h in breve:
                v=a[r,b]
                assert sum(list(v.values())[3:])==3**b
                cols=v['libre']+v['izquierda']
                producto=cols*breve[h]
                saldo=min(anterior,producto)
                assert not b or saldo<=3*actual[r,b-1]
                listado.append((r,b,h,cols,breve[h],anterior,producto,saldo))
                if b==14 and saldo*10**7<den<=anterior*10**7:
                    print(r,'cabecera',h,'columnas',cols,'antes y ahora por mil millones',
                          *(f'{Decimal(t)*10**9/den:.12f}' for t in (anterior,saldo)))
            assert 0<saldo<=anterior<=den and (not b or saldo<=3*actual[r,b-1])
            nmejora+=int(saldo<anterior)
            if saldo*10**7<den<=anterior*10**7:
                nuevas.append(r)
            actual[r,b]=saldo
        vals=[actual[r,b] for r in padres]
        m=max(vals)
        peor=padres[vals.index(m)]
        total=sum(vals)
        superan=sum(t*10**7<den for t in vals)
        p=(den-m)*10**14//den
        q=(6800*den-total)*10**14//(6800*den)
        assert (den-m)*10**14>p*den and (6800*den-total)*10**14>q*6800*den
        totales.append((b,peor,m,den,total,p,q,nmejora,superan,6800-superan))
        if b in (0,14) or nuevas:
            print('Nivel',b,'peor',peor,'piso',Decimal(p)/10**12,'media',Decimal(q)/10**12,
                  'mejoran',nmejora,'superan',superan,'nuevos',nuevas)
    assert len(listado)==750
    escribir(op.salida/'cincuenta.csv','padre b cabecera columnas binarias anterior producto mejor',listado)
    escribir(op.salida/'union.csv','nivel peor abiertas denominador suma cobertura_x10a12 media_x10a12 mejoran superan pendientes',totales)
    escribir(op.salida/'detalle','padre nivel abiertas',((r,b,v) for (r,b),v in sorted(actual.items())))
    print('sha256 del detalle',sha256((op.salida/'detalle').read_bytes()).hexdigest())
if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for n in ('previo','breve','columnas','salida'):
        p.add_argument('--'+n,type=Path,required=True)
    if not __debug__:
        p.error('Se requieren comprobaciones activas')
    hacer(p.parse_args())
