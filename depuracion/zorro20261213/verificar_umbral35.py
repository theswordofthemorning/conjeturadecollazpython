"""Segundo control del umbral. Enteros elevados y palabras binarias del tramo final."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
import json
from pathlib import Path


def centro_real(L):
    # Construye un entero de la clase 91 con s=90 y demora exacta L.
    # Lee los pasos de T desde el origen hasta el fin de la demora.
    s = 90
    n = 91
    for i in range(s):
        if visita(n,16)[0]>>i & 1 == 0:
            n += 589824<<i
    for i in range(29):
        if (visita(n,16+s)[0]+1-474728107)>>i & 1:
            n += 589824<<(s+i)
    h = 16+s+29
    for i in range(L+1):
        if (visita(n,h)[0]+1-(1<<L))>>i & 1:
            n += 589824<<(s+29+i)
    q,r = divmod(visita(n,16)[0]+1,1<<s)
    assert not r and q%2 and pow(3,s-9,2**29)*q%2**29==288248217
    y,w = visita(n,h+L)
    assert w==11+s+6+L and y%2==0
    assert ((y+1)<<(29+L))==3**(96+L)*q+1815560973*3**L
    return q,y+1


def cortes_enteros(L,ejemplo=None):
    if L is None:
        q = 1
        T = 96
        centro = 3**T
    else:
        T = 96+L
        q,centro = centro_real(L)
    visto = ejemplo is None
    escalas = [3**(T-f)*q for f in range(T+1)]
    if L==0:
        pendientes = [(centro,0,0)]
    else:
        pendientes = [(2*centro-1,1,0)]
    cuenta = Counter()
    ceros = []
    frontera = defaultdict(set)
    while pendientes:
        x,e,f = pendientes.pop()
        # Todas las preimágenes impares consecutivas de la entrada actual.
        while True:
            assert f<T and x>0
            if L is not None and (x<<(29+L))==escalas[f]<<(e+f):
                ceros.append([e,f])
                break
            if not visto and e==ejemplo[0] and f==ejemplo[1]:
                visto = (x<<(29+L))-(escalas[f]<<(e+f))==ejemplo[2]
            cuenta[e,f] += 1
            if L is not None and f>=28+L:
                assert e>=18
                frontera[f-L-6].add((e,x-(escalas[f]<<(e+f-29-L))))
            if e<29:
                pendientes.append((2*x-1,e+1,f))
            if x%3:
                break
            x = 2*(x//3)
            f += 1
    assert visto
    return cuenta,sorted(ceros),frontera


def comprobar_inversas(ruta):
    filas = [json.loads(l) for l in (ruta/'inversas_35_20261215.jsonl').read_text().splitlines()]
    ventanas = [json.loads(l) for l in (ruta/'frontera_35_20261215.jsonl').read_text().splitlines()]
    assert [l[0] for l in filas]==list(range(33))
    assert [l[0] for l in ventanas]==list(range(22,45))
    v = {s:set(map(tuple,grupo)) for s,grupo in ventanas}
    union = defaultdict(set)
    for L,n,mayor,largo,ceros,ejemplo,margen in filas:
        tabla,c,f = cortes_enteros(L,ejemplo)
        assert c==ceros==([[23,6],[24,5]] if L==0 else [])
        for s,grupo in f.items():
            union[s].update(grupo)
        assert margen==max(3*(b-L)-5*a for a,b in tabla)<=12
        assert n==sum(tabla.values())+len(c)
        assert largo==max(b-L-6 for a,b in tabla)
        for e,b in tabla:
            g = 13+35+6+L-b
            assert g>=0 and (2**(b+e)*3**g>9*2**(45+35+L))
        assert mayor==max(b-L-19+max(g for g in range(51)
                   if 2**e*3**g<=9*2**(26+g)) for e,b in tabla)
    assert union==v
    tabla,c,f = cortes_enteros(None)
    assert not c and not f and sum(tabla.values())==192488 and max(b for a,b in tabla)==32
    print('Inversas desde la clase 91, s=90, verificadas para L=0 a 32 y referencia de la cola.')
    return v


def visita(x,j):
    w = 0
    for _ in range(j):
        a = x%2
        x = x//2 + a*(x+1)
        w += a
    return x,w


def imagenes():
    # Resto aumentado de la salida de cada palabra de paridad. Si el
    # último paso es par se aplica (x+1)/2, si es impar se aplica 3x/2.
    # Índices internos por peso w y exceso d de reloj sobre el peso.
    tabla = {}
    for w in range(19):
        modulo = 3**w
        mitad = (modulo+1)//2
        for d in range(7):
            if w==0:
                restos = {0}
            else:
                restos = {3*x*mitad%modulo for x in tabla[w-1,d]}
                if d:
                    restos.update((x+1)*mitad%modulo for x in tabla[w,d-1])
            tabla[w,d] = restos
            if w+d<=11:
                directos = [visita(m,w+d) for m in range(1<<(w+d))]
                assert restos=={(z+1)%modulo for z,p in directos if p==w}
    return tabla


def ultimas(frontera,hojas):
    tabla = imagenes()
    assert len(hojas)==len(set(hojas))==6800
    grupos = defaultdict(list)
    for r in hojas:
        x,w = visita(r,16)
        grupos[w+2].append(x+1)
    assert set(grupos)==set(range(13,19))
    total = 0
    for p,padres in sorted(grupos.items()):
        s = 9
        while 16*3**(p+s+2)<=9*2**(45+s):
            s += 1
        assert 22<=s<=35
        pares = set.union(*(grupo for i,grupo in frontera.items() if i>=s))
        revisadas = 0
        for e in sorted({a for a,delta in pares}):
            presupuesto = 9<<(39-e)
            if (1<<p)>presupuesto:
                continue
            assert presupuesto < 1<<(p+7)
            # Para e<23 se multiplica por la potencia de dos que falta.
            escala = 1<<max(0,23-e)
            origenes = [x<<max(0,e-23) for x in padres]
            firmas = []
            for w in range(p+1):
                m = 3**w
                restos = set()
                for d in range(7):
                    if (1<<(w+d))*3**(p-w)<=presupuesto:
                        restos.update(escala*x%m for x in tabla[w,d])
                if restos:
                    firmas.append((m,restos))
            for a,delta in pares:
                if a!=e:
                    continue
                for x in origenes:
                    assert all((x+escala*delta)%m not in rs for m,rs in firmas)
                    revisadas += 1
        print('Imágenes por paridad, p, umbral, cruces',p,s,revisadas)
        total += revisadas
    print('Cruces verificados',total)


def borde(hojas):
    n = 4795352939260536429477979
    m = 3374969666961338171995519
    B = 3828789267689880473441328
    M = 9*2**79
    assert n%589824==91 in hojas and 0<m<n and 0<B<M and B%16==0
    for u in (0,1,3):
        a,b = n+M*u,m+B*u
        x,w = visita(a,16)
        q,r = divmod(x+1,2**34)
        assert q%2 and not r and 3**25*q%2**29==288248217
        y,p = visita(a,79)
        z,j = visita(b,4)
        assert y==z and w==11 and p==51 and j==4 and B*3**j==16*3**(p+2)
    # Supone una fecha exacta de 81 o más y la visita ya funciona en 79.
    print('Borde s=34 con levantamientos verificado.')


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--directorio',type=Path,required=True)
    parser.add_argument('--pendientes',type=Path,required=True)
    args = parser.parse_args()
    hojas = json.loads(args.pendientes.read_text())
    ultimas(comprobar_inversas(args.directorio),hojas)
    borde(hojas)
