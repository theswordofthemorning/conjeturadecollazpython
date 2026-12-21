"""Verificar un plazo para todos los padres en una banda fija de parámetros."""
from argparse import ArgumentParser
from pathlib import Path
import csv
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ceros import directo, retrogrado, trayectoria, umbral


def leer(ruta, padres, ancho, fin):
    archivo = iter(ruta.read_text().splitlines())
    for r in padres:
        padre, cantidad = map(int, next(archivo).split())
        assert r == padre and 0 <= cantidad <= 2**ancho
        datos = {}
        for _ in range(cantidad):
            t, j = map(int, next(archivo).split())
            assert 0 <= t < 2**ancho and t not in datos and 16 <= j <= fin
            datos[t] = j
        yield datos
    assert next(archivo, None) is None


def clasico(n, tope):
    i = w = 0
    n0 = n
    while i-w < tope:
        i += 1
        if n%2:
            n = 3*n+1
            w += 1
        else:
            n //= 2
            if n < n0:
                return i-w, w, n
    raise ValueError(n0)


def bajo(padres, limite):
    # La barrera para el resto del control presupone n≥2^26.
    maximo = (0,0,0)
    for r in padres:
        for t in range(128):
            n = r+589824*t
            j, w, y = clasico(n, limite)
            if j > maximo[0]:
                x, v = trayectoria(n,j)
                assert min(x[:-1]) >= n > x[-1]
                assert (v[-1], x[-1]) == (w,y)
                maximo = j,r,t
    return maximo


def filas(padres, op):
    datos = leer(op.bifurca,padres,op.bits,op.fecha)
    otros = leer(op.bloques,padres,op.bits,op.fecha)
    for r, candidatos, extra in zip(padres, datos, otros, strict=True):
        buenos = set()
        for t, fin in extra.items():
            valores, w = trayectoria(r+589824*t,op.fecha)
            if fin < op.fecha-12:
                assert valores[fin] >= 2**117
            # Se verifica con potencias en vez del cociente de la primera vía.
            if all(3**w[j] > 2**j for j in range(16,op.fecha+1)):
                buenos.add(t)
        mismos = set()
        salida = []
        for t, fin in sorted(candidatos.items()):
            n = r+589824*t
            x, w = trayectoria(n,op.tope)
            if fin < op.fecha:
                assert x[fin] > (2**128-2)//3
            if not all(w[j] >= umbral(j) for j in range(16,op.fecha+1)):
                continue
            mismos.add(t)
            j, peso, y = clasico(n,op.tope)
            assert j == next(i for i,z in enumerate(x) if z < n)
            assert (peso,y) == (w[j],x[j]) and 3**peso < 2**j
            assert op.fecha < j
            h = directo(x,w,op.tope)
            assert retrogrado(x,w,h-1) and not retrogrado(x,w,h)
            assert h <= j
            salida.append((r,t,n,h,j,peso,y))
        assert buenos == mismos, (r,buenos ^ mismos)
        yield from salida


def verificar(op):
    padres = [int(fila.split()[0]) for fila in op.padres.read_text().splitlines()]
    assert len(padres) == len(set(padres)) == 6800
    assert all(1 < r < 589824 for r in padres)
    assert all(3**(umbral(j)-1) < 2**j < 3**umbral(j) for j in range(16,op.fecha+1))
    assert 3**4961*(2**26+1)**7863 < (2*2**26)**7863
    if op.solo_bajos:
        print("máximo para t < 128, padre, parámetro", *bajo(padres,op.fecha))
        return
    assert op.bifurca and op.bloques and op.salida
    datos = list(filas(padres,op))
    with op.salida.open("w",encoding="utf-8") as f:
        tabla = csv.writer(f, lineterminator="\n")
        tabla.writerow(["padre","t","origen","descarte","primer_descenso","peso","menor"])
        tabla.writerows(datos)
    print("padres",len(padres),"bits",op.bits,"orígenes",len(padres)*2**op.bits)
    for b in range(7,op.bits+1):
        muestra = [f for f in datos if f[1] < 2**b]
        signo = [f for f in muestra if f[3] > op.fecha]
        print("bits",b,"sin descenso",len(muestra),"padres",len({f[0] for f in muestra}),
              "signo",len(signo),"padres",len({f[0] for f in signo}))
    for campo in (3,4):
        if datos:
            print("máximo",campo,*max(datos,key=lambda f:f[campo]))
    if signo:
        print("menor conservado",*min(signo,key=lambda f:f[2]))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres",type=Path,required=True)
    p.add_argument("--bifurca",type=Path)
    p.add_argument("--bloques",type=Path)
    p.add_argument("--salida",type=Path)
    p.add_argument("--bits",type=int,required=True)
    p.add_argument("--fecha",type=int,required=True)
    p.add_argument("--tope",type=int,required=True)
    p.add_argument("--solo-bajos",action="store_true")
    opciones = p.parse_args()
    assert 7 <= opciones.bits <= 40 and 16 <= opciones.fecha < opciones.tope <= 8192
    verificar(opciones)
