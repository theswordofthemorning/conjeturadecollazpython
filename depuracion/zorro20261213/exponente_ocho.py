"""Exponente ternario mínimo para conservar el coste del 88 en toda una progresión."""
import argparse
import json
from functools import lru_cache
from math import gcd
from pathlib import Path


def exigir(p, dato):
    if not p:
        raise ValueError(dato)


def permiso(r, s):
    potencia = (r+1) & -(r+1)
    exigir(s % (4*potencia) == 0, (r, s))
    return (r+1)//potencia * pow(3, potencia.bit_length()-1, 4) % 4 == 3


def entrada(r, s, delta, modulo, resto, factor):
    # Primer t positivo de la congruencia. Un coste decreciente permite avanzar.
    g = gcd(s, modulo)
    if (resto-r) % g:
        return None
    paso = modulo//g
    t = ((resto-r)//g * pow(s//g, -1, paso)) % paso or paso
    margen = factor*delta-s
    exceso = r-(factor*88+(2 if modulo == 81 else 0))
    if margen > 0 and exceso >= margen*t:
        t += ((exceso-margen*t)//(paso*margen)+1)*paso
    return t if exceso < margen*t else None


def examinar(J, e):
    delta = 4*3**e
    tres = [3**j for j in range(J+1)]

    def viable(r, s, j):
        # Un origen anterior vale a lo sumo 72m−79, incluso a la derecha.
        i = J-j
        if (s << i) < tres[i]*72*delta:
            return True
        return ((r+s+1) << i) <= tres[i]*(72*(88+delta)-78)

    def libre(r, s, j):
        # Sin otra cifra ternaria fija se fuerzan i impares y el extremo derecho.
        i = J-j
        modulo = 81*tres[i]
        exigir((s << i) < tres[i]*72*delta, (J, e, r, s, j))
        t = ((21*tres[i]-((r+1) << i))*pow(s << i, -1, modulo)) % modulo or modulo
        margen = tres[i]*72*delta-(s << i)
        exceso = ((r+1) << i)-6339*tres[i]
        if exceso >= margen*t:
            t += ((exceso-margen*t)//(margen*modulo)+1)*modulo
        return t, "O"*i+"y"

    @lru_cache(None)
    def prefijo(r, s, j):
        if not viable(r, s, j):
            return None
        for mod, resto, factor, lado in ((9, 2, 8, "x"), (81, 20, 72, "y")):
            t = entrada(r, s, delta, mod, resto, factor)
            if t is not None:
                return t, lado
        if j == J:
            return None
        if s % 3:
            return libre(r, s, j)
        if r % 3 == 2:
            dato = prefijo((2*r-1)//3, 2*s//3, j+1)
            if dato:
                return dato[0], "O"+dato[1]
        dato = prefijo(2*r, 2*s, j+1)
        if dato:
            return dato[0], "E"+dato[1]
        return None

    @lru_cache(None)
    def bajadas(r, s):
        if not viable(r, s, 0):
            return None
        dato = prefijo(r, s, 0)
        if dato:
            return dato
        exigir(s % 3 == 0, (r, s))
        ramas = []
        if r % 3 == 1:
            ramas.append(((4*r-1)//3, 4*s//3, "D"))
        ramas.append((2*r, 2*s, "P"))
        if r % 2:
            ramas.append(((3*r+1)//2, 3*s//2, "R"))
        if permiso(r, s):
            ramas.append((2*r+1, 2*s, "V"))
        for a, b, op in ramas:
            w = bajadas(a, b)
            if w:
                return w[0], op+w[1]
        return None

    v = bajadas(88, delta)
    n, p = bajadas.cache_info().currsize, prefijo.cache_info().currsize
    bajadas.cache_clear()
    prefijo.cache_clear()
    return v, n, p


def testigo(e, t, ruta):
    # Las letras de ruta están en orden inverso desde m.
    a = 88+4*3**e*t
    for op in ruta[:-1]:
        if op in "PE":
            a *= 2
        elif op == "O":
            a = (2*a-1)//3
        elif op == "D":
            a = (4*a-1)//3
        elif op == "R":
            a = (3*a+1)//2
        elif op == "V":
            a = 2*a+1
        else:
            raise ValueError(op)
    lado = ruta[-1]
    l = (a-2)//9 if lado == "x" else (a-20)//81
    bajadas = ruta[:-1].rstrip("EO")[::-1]
    return dict(t=t, lado=lado, indice=l, j=len(ruta)-1-len(bajadas), bajadas=bajadas)


def generar(tope, salida):
    e = 2
    anterior = None
    with salida.open("w", encoding="utf-8", newline="\n") as f:
        for j in range(tope+1):
            while True:
                v, b, p = examinar(j, e)
                if v is None:
                    break
                anterior = testigo(e, *v)
                e += 1
            exigir(anterior is not None, (e, j))
            fila = dict(plazo=j, exponente=e, bajadas=b, prefijos=p, inferior=anterior)
            print(json.dumps(fila, ensure_ascii=False, separators=(",", ":")), file=f)
            print(j, e, b, p, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plazo", type=int)
    parser.add_argument("salida", type=Path)
    args = parser.parse_args()
    if args.plazo < 0:
        parser.error("plazo negativo")
    generar(args.plazo, args.salida)
