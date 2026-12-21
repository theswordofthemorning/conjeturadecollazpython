"""Codex B. Cotejo ligero de los resúmenes. No rehace las dos tablas grandes."""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256
import csv

C = Path(__file__).resolve().parent
ARCH = {'Saldo':'final16/saldo.csv','Union':'final16/union.csv','Pendientes':'final16/pendientes.csv',
        'Resumen':'final16/resumen.csv','Cruces':'J23/cruces.csv','Cercanos':'J23/cercanos.csv',
        'Medidas':'J23/medidas.csv','Resultado':'final16/resultado','Revision':'resumen.log',
        'Cotejo':'comparacion.log'}


def leer(p):
    with p.open() as f:return list(csv.DictReader(f))


def revisar(op):
    huellas={k:v for v,k in (l.split() for l in (C/'CodexBHuellas16.txt').read_text().splitlines())}
    for a,b in ARCH.items():
        p=C/('CodexB'+a+'16.'+('csv' if b.endswith('.csv') else 'txt'))
        assert sha256(p.read_bytes()).hexdigest()==huellas[b]
    assert len({huellas['J23/sA'],huellas['J23/sB']})==1
    assert len({huellas['prefijos16A'],huellas['prefijos16B'],huellas['final16/prefijos']})==1
    assert sum(int(l.split()[1]) for l in (C/'CodexBCotejo16.txt').read_text().splitlines())==19*2*3**15
    A=op.anterior
    anterior={(int(x['padre']),int(x['nivel'])):int(x['despues']) for x in leer(A/'CodexBSaldo49.csv')}
    nuevas={}
    for x in leer(C/'CodexBSaldo16.csv'):
        p,b,a,c,m,n=map(int,x.values())
        assert n==3**b<<373 and a==anterior[p,b] and a==c+m and 0<c<a
        nuevas[p,b]=c
    assert len(nuevas)==len(anterior)==75
    antes=leer(A/'CodexBUnion49.csv')
    union=leer(C/'CodexBUnion16.csv')
    casos=leer(C/'CodexBCruces16.csv')
    topes=leer(C/'CodexBResumen16.csv')
    assert len(antes)==len(union)==len(topes)==15 and len(casos)==5
    for fila in casos:
        p,b,a,c,n=map(int,fila.values())
        assert c*10**7<n<=a*10**7 and n==3**b<<373 and p%65536!=65535
    for i,(v,f,g) in enumerate(zip(antes,union,topes)):
        b,p,a,n,s,piso,media,_,superan=map(int,f.values())
        assert b==i and n==3**b<<373 and a==nuevas[p,b]==max(c for (r,j),c in nuevas.items() if j==b)
        assert a<int(v['abiertas']) and 0<s<int(v['suma'])
        assert piso==(n-a)*10**14//n and media==(6800*n-s)*10**14//(6800*n)
        nuevos=sum(int(x['nivel'])==b for x in casos)
        assert superan==int(v['superan'])+nuevos
        assert [b,p,piso,media,superan,nuevos]==list(map(int,g.values()))
    ix={}
    for v in leer(C/'CodexBPendientes16.csv'):
        p,r,a=(int(v[k]) for k in ('padre','cabecera','abiertas'))
        assert p%65536==r and p not in ix and a*10**7>=n and a<=int(union[-1]['abiertas'])
        ix[p]=a
    assert len(ix)==6800-int(union[-1]['superan'])==446
    for (p,b),a in nuevas.items():
        if b==14:assert ix[p]==a
    assert {int(x['padre']):int(x['abiertas']) for x in leer(C/'CodexBCercanos16.csv')}=={
        p:a for p,a in ix.items() if a*10**9<120*n}
    assert sum(ix.values())<=s
    print('Diez huellas y el resumen de los quince niveles concuerdan.')
    print('Pendientes a catorce tritos',len(ix),'cabeceras',len({p%65536 for p in ix}))
    print('Más cercano',min(ix,key=ix.get),'peor',max(ix,key=ix.get))


if __name__=='__main__':
    a=ArgumentParser(description=__doc__)
    a.add_argument('--anterior',type=Path,default=C.parent/'CodexB49')
    if not __debug__:a.error('se necesitan comprobaciones')
    revisar(a.parse_args())
