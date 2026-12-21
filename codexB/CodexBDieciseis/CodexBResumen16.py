"""Codex B. Verificar la sustitución en los 102000 pares padre/profundidad."""
from argparse import ArgumentParser
from pathlib import Path
from collections import Counter
from csv import DictReader,writer
from decimal import Decimal,getcontext
getcontext().prec=45


def leer(p):
    with p.open() as f:
        for r in DictReader(f):
            yield {k:int(v) for k,v in r.items()}


def columnas(p):
    r={}
    for x in leer(p/'detalle'):
        k=x['padre'],x['nivel']
        assert k not in r
        r[k]=x['abiertas']
    assert len(r)==102000
    return r


def sacar(p,cab,datos):
    with p.open('w',newline='') as f:
        w=writer(f,lineterminator='\n')
        w.writerow(cab.split())
        w.writerows(datos)


def revisar(antes,ahora,parcial):
    viejo=columnas(antes)
    nuevo=columnas(ahora)
    medio=columnas(parcial)
    assert viejo.keys()==nuevo.keys()==medio.keys()
    padres=sorted({x for x,b in viejo})
    assert len(padres)==6800 and len({x%65536 for x in padres})==1360
    saltos=[]
    cerca=[]
    resumen=[]
    for b,(f,g) in enumerate(zip(leer(antes/'union.csv'),leer(ahora/'union.csv'),strict=True)):
        d=3**b<<373
        assert f['nivel']==b==g['nivel'] and g['denominador']==f['denominador']==d
        primero=[viejo[x,b] for x in padres]
        ultimo=[nuevo[x,b] for x in padres]
        assert all(0<c<a<d for a,c in zip(primero,ultimo))
        for x in padres:
            assert medio[x,b]==(viejo if x%65536==65535 else nuevo)[x,b]
            if b: assert nuevo[x,b]<=3*nuevo[x,b-1]
            if 10**7*nuevo[x,b]<d<=10**7*viejo[x,b]:saltos.append((x,b,viejo[x,b],nuevo[x,b],d))
            if b==14 and d<=10**7*nuevo[x,b]:
                ppb=Decimal(10**9*nuevo[x,b])/d
                cerca.append((x,x%65536,nuevo[x,b],f'{ppb:.12f}'))
        for fila,datos in [(f,primero),(g,ultimo)]:
            a,z,n=max(datos),sum(datos),len(datos)
            assert a==fila['abiertas'] and z==fila['suma'] and padres[datos.index(a)]==fila['peor']
            assert fila['cobertura']==(d-a)*10**14//d
            assert fila['media']==(n*d-z)*10**14//(n*d)
            assert fila['superan']==sum(10**7*m<d for m in datos)
        resumen.append((b,g['peor'],g['cobertura'],g['media'],g['superan'],g['superan']-f['superan']))
    assert len(resumen)==15 and len(cerca)==446 and len(saltos)==5
    assert set(saltos)=={tuple(v.values()) for v in leer(parcial/'cruces.csv')}
    cerca.sort(key=lambda a:(a[2],a[0]))
    for x in leer(parcial/'cercanos.csv'):
        assert nuevo[x['padre'],14]==x['abiertas']
    sacar(ahora/'pendientes.csv','padre cabecera abiertas ppb_redondeadas',cerca)
    sacar(ahora/'resumen.csv','nivel peor cobertura_x10a12 media_x10a12 superan nuevos',resumen)
    print('102000 mejoras estrictas respecto a 49. Primeros cinco cruces por nivel',[(r,b) for r,b,*_ in saltos])
    print('Padres pendientes y cabeceras',len(cerca),len(set(t[1] for t in cerca)))
    print('Peso de las cabeceras',sorted(Counter(peso(v[1]) for v in cerca).items()))
    print('Más próximo',cerca[0][0],cerca[0][-1])
    print('Peor',cerca[-1][0],cerca[-1][-1])


def peso(z):
    p=0
    for i in range(16):
        p+=z%2
        z=z//2 if z%2==0 else (3*z+1)//2
    return p


if __name__=='__main__':
    a=ArgumentParser(description=__doc__)
    for nombre in ['antes','ahora','parcial']:a.add_argument(nombre,type=Path)
    if not __debug__:a.error('se precisan las aserciones')
    p=a.parse_args()
    revisar(p.antes,p.ahora,p.parcial)
