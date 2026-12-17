"""Pérdida de mínimos por dos redes y por búsqueda exhaustiva de caminos."""
import argparse
from array import array

from control_cierre_techo import fuente
from control_regreso_total import exigir
from control_techo_terminal import anadir, representante, unir


def aristas(x):
    if x % 2 == 0:
        yield x//2
    if x > 1 and x % 4 == 1:
        yield (3*x+1)//4
    if x % 3 == 2:
        yield (2*x-1)//3
    if x > 1 and x % 2:
        a = x+1
        r = (a & -a).bit_length()-1
        if (a >> r)*(-1)**r % 4 == 1:
            yield x//2


def recorrer(grafo, x):
    pendientes = [x]
    vistos = {x}
    while pendientes:
        for y in grafo[pendientes.pop()]:
            if y not in vistos:
                pendientes.append(y)
                vistos.add(y)
    return min(vistos)


def revisar(hasta, borde):
    completa = array("I", range(hasta+1))
    hojas = array("I", range(hasta+1))
    grafo = [set() for _ in range(borde+1)]
    minimos = set()
    precios = {}
    antes = iguales = despues = cierres = 0
    primera = {}
    for h in range(2, hasta+1):
        vecinos = list(aristas(h))
        perdidos = set()
        if vecinos:
            hojas[h] = representante(hojas, min(vecinos))
        else:
            minimos.add(h)
        if h % 24 == 17:
            n = h//24
            s, d = fuente(n), 18*n+13
            a = representante(hojas, s)
            b = representante(hojas, d)
            exigir(a == representante(completa, s) and b == representante(completa, d), h)
            if a == b:
                cierres += 1
            else:
                m = max(a, b)
                exigir(m in minimos and m not in precios and m < h, (m, h))
                perdidos.add(m)
                precios[m] = h
                x = m+1
                r = (x & -x).bit_length()-1
                valor = (x >> r)*3**r
                exigir(valor % 36 == 27, (m, h, valor))
                propio = 24*(valor//36)+17
                antes += h < propio
                iguales += h == propio
                despues += h > propio
                caso = "antes" if h < propio else "después" if h > propio else "igual"
                primera.setdefault(caso, (m, h, propio))
            unir(hojas, s, d)
        fusiones, _ = anadir(completa, h)
        exigir(fusiones == int(bool(vecinos))+len(perdidos), (h, fusiones))
        for x in [h]+vecinos:
            exigir(representante(hojas, x) == representante(completa, x), (h, x))
        if h <= borde:
            for x in vecinos:
                grafo[h].add(x)
                grafo[x].add(h)
            exigir(perdidos == {m for m in minimos if recorrer(grafo, m) < m}, h)
        minimos -= perdidos
    exigir(len(precios)+cierres == (hasta+7)//24, hasta)
    exigir(minimos == {x for x in range(2, hasta+1) if representante(completa, x) == x}, hasta)
    print("techo", hasta, "búsqueda por caminos hasta", borde)
    print("precios", len(precios), "cierres", cierres, "mínimos >1 que permanecen", len(minimos))
    print("respecto a la altura propia", antes, iguales, despues)
    for caso, datos in primera.items():
        print(caso, "m, precio y altura propia", *datos)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    parser.add_argument("--caminos", type=int, required=True)
    args = parser.parse_args()
    if not 1 <= args.caminos <= args.hasta:
        parser.error("Se requiere 1 ≤ caminos ≤ hasta")
    revisar(args.hasta, args.caminos)


if __name__ == "__main__":
    main()
