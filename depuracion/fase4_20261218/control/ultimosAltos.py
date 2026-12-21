"""Visita de reloj mayor que L y destinos que permanecen altos."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import escribir
from precioNatural import t

CAMPOS = ('L X C candidatos imagenes recorridos largos ultimos posibles '
          'sin_corta sin_cita tarde_larga tarde_ultima tarde_fuera')


def serie(tope):
    for l in range(tope+1):
        yield l, 1<<l, 2
        yield l, (2<<l)-1, 3


def destinos(l, x, c):
    def seguir(y, a):
        v = y
        potencia = 1
        for j in range(1,l+1):
            if v%2:
                potencia *= 3
            v = t(v)
            if v<x:
                return 0
            assert 1<<j <= 2*a*potencia
        return v

    semillas = set()
    candidatos = 0
    for y in range(1,2*x):
        z = seguir(y,2)
        if z:
            semillas.add(z)
            candidatos += 1
    huella = set()
    for z in semillas:
        for _ in range(8192):
            if z<x or z in huella:
                break
            huella.add(z)
            z = t(z)
        else:
            raise ValueError(('No terminó el tramo',z))
    rec = {v for v in huella if v<c*x}
    altos = {y for y in range(x,c*x) if seguir(y,c)}
    largos = rec & altos
    ultimos = rec - altos
    assert len(ultimos)<=l*len(semillas)
    return (candidatos,len(semillas),len(rec),len(largos),len(ultimos),len(altos)), largos, ultimos


def calcular(tope):
    pruebas = list(serie(tope))
    pendientes = {}
    z0 = {}
    for a in pruebas:
        z0.setdefault(a[1],[]).append(a)
    resultados = {}
    anteriores = {}
    for x in range(1,2*max(z0)):
        for a in z0.get(x,()):
            b, largas, ultimas = destinos(*a)
            pendientes[a] = (b,largas,ultimas,set(),[0]*5)
        for a in tuple(pendientes):
            l,inicio,c = a
            b,largas,ultimas,imagen,r = pendientes[a]
            v = x
            for _ in range(l):
                v = t(v)
            d = anteriores.get(v)
            if d is None or d>l:
                assert v>=x and v not in imagen
                imagen.add(v)
                r[0] += 1
                if d is None:
                    r[1] += 1
                elif v>=c*inicio:
                    r[4] += 1
                elif v in largas:
                    r[2] += 1
                else:
                    assert v in ultimas
                    r[3] += 1
            if x+1==2*inicio:
                assert r[0]==sum(r[1:])
                resultados[a] = (*a,*b,*r)
                del pendientes[a]
        z = x
        for d in range(8192):
            if anteriores.get(z,8192)<=d:
                break
            anteriores[z] = d
            z = t(z)
        else:
            raise ValueError(('No terminó la ruta',x))
    assert not pendientes
    return [resultados[a] for a in pruebas]


if __name__=='__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--tope',type=int,required=True)
    p.add_argument('--salida',type=Path,required=True)
    op = p.parse_args()
    assert 0<=op.tope<=20
    datos = calcular(op.tope)
    escribir(op.salida,CAMPOS,datos)
    print('Ventanas',len(datos),'totales de las últimas cinco columnas',
          *[sum(f[i] for f in datos) for i in range(-5,0)])
