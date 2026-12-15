"""Registro por término aditivo de las reuniones y ternas tras salir."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json

from control_bandas_fase3 import punto
from control_salida_ocho import escribir

AQUI = Path(__file__).resolve().parent
PRIMERAS = (11111,33333)


def mascara(fila,h):
    # Sólo el nivel tres puede faltar en el interior de una cola de niveles.
    m = sum(1<<i for i,f in enumerate(fila) if f)
    assert m in (255,254,250,252,248,240,224,192,128)
    return m | (((1<<h)-1)&~255)


def palabras(h):
    # El bit u marca que existe una palabra con u impares y término d.
    # El primer paso es par. Todos los términos de distinta palabra y peso
    # deben ser distintos a peso fijo.
    tabla = {1:1}
    for i in range(1,h):
        nueva = {}
        for d,uv in tabla.items():
            par = d+(1<<i)
            impar = 3*d
            assert not nueva.get(par,0)&uv
            nueva[par] = nueva.get(par,0)|uv
            assert not nueva.get(impar,0)&(uv<<1)
            nueva[impar] = nueva.get(impar,0)|(uv<<1)
        tabla = nueva
    return tabla


def clasificar(h):
    tabla = palabras(h)
    hist = Counter()
    casos = []
    primeras = {}
    n = 1<<h
    inv = [pow(3,-u,n) for u in range(h)]
    posiciones = [None]*(n//2)
    for d,uv in tabla.items():
        delta = n if d%3 else 0
        assert (d+delta)%3==0 and 3*d>delta
        izq = tabla.get((d+delta)//3,0)
        der = tabla.get(3*d-delta,0)
        resto = uv
        while resto:
            bit = resto&-resto
            resto -= bit
            u = bit.bit_length()-1
            # Bit k-1 si el peso de la rama visitante es u+k, u+k−1 o u+k+1.
            f,l,r = uv>>(u+1),izq>>u,der>>(u+2)
            hist[f,l,r] += 1
            W = -d*inv[u]%n
            assert W%2 and posiciones[W//2] is None
            posiciones[W//2] = d,u
            if l and r or h in (16,17):
                if l and r:
                    casos.append([W,d,u,1 if delta else 2,f,l,r])
                if W in PRIMERAS:
                    primeras[W] = f,l,r
    assert sum(hist.values())==1<<(h-1)
    for W,d,u,c,f,l,r in casos:
        if c==2:
            for k in range(1,h-u+1):
                z = W*pow(3,-k,n)%n
                dy,v = posiciones[z//2]
                if v>u+k:
                    assert dy>=3**(v-u-k)*d
    return hist,sorted(casos),primeras


def contar(salida,tope):
    assert 17<=tope<=23
    padres = {r:mascara(fila,tope) for r,*fila in map(json.loads,
              (AQUI/'vecinos_20261215.jsonl').read_text().splitlines())}
    assert len(padres)==6800
    masas = Counter(padres.values())
    largas = añadidas = 0
    print('h, total, D distintos de terna, palabras con terna, F, C, ambas, sólo C')
    with (salida/'firmas_copa17_20261215.jsonl').open('w') as a, \
         (salida/'clases_copa17_20261215.jsonl').open('w') as b:
        for h in range(1,tope+1):
            hist,casos,primeras = clasificar(h)
            votos = Counter()
            for (f,l,r),c in hist.items():
                for m,d in masas.items():
                    codigo = int(bool(m&f))+2*int(bool(m&l and m&r))
                    votos[codigo] += c*d
            for W,d,u,c,f,l,r in casos:
                if c==2:
                    largas += 1
                    añadidas += sum(a for m,a in masas.items() if not m&f and m&l and m&r)
            tot = 6800<<(h-1)
            assert sum(votos.values())==tot
            print(h,tot,len({fila[1] for fila in casos}),len(casos),
                  votos[1]+votos[3],votos[2]+votos[3],votos[3],votos[2])
            escribir(a,dict(h=h,firmas=sorted([*clave,v] for clave,v in hist.items()),
                            ternas=casos,votos=[votos[i] for i in range(4)]))
            if h in (16,17):
                for W in PRIMERAS:
                    f,l,r = primeras[W]
                    codigos = [int(bool(m&f))+2*int(bool(m&l and m&r)) for m in padres.values()]
                    fila = punto('abc_copa17',W,h,list(padres),codigos)
                    fila['fecha'] = '2026-12-15'
                    escribir(b,fila)
                    print('W, h, códigos 0 a 3',W,h,*[codigos.count(i) for i in range(4)])
    print('Palabras C2 sin ventaja y cruces con C2 sin F, acumulando cortes',largas,añadidas)


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida',type=Path,required=True)
    parser.add_argument('--tope',type=int,required=True)
    args = parser.parse_args()
    contar(args.salida,args.tope)
