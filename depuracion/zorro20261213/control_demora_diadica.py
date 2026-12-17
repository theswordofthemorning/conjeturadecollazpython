"""Barrera de paridades, mínimos de componentes y demora ordinaria."""
import argparse
from array import array
from math import comb

from control_regreso_total import exigir, paso
from control_techo_terminal import anadir, representante


def arboles(h):
    estricta = [1]
    holgada = [1]
    total = 1
    yield 1, 1, 1, 1
    for i in range(1, h+1):
        for margen, fila in ((1, estricta), (2, holgada)):
            fila.append(0)
            for r in range(i, -1, -1):
                fila[r] = (fila[r]+(fila[r-1] if r else 0)
                            if 2**i <= margen*3**r-(margen-1) else 0)
        w = next(r for r in range(i+1) if 3**r >= 2**i)
        exigir(i*estricta[w] >= comb(i, w), (i, w))
        total += sum(holgada)
        yield sum(estricta), sum(holgada), total, estricta[w]


def tarda(x, h):
    y = x
    for _ in range(h):
        y = paso(y)
        if y < x:
            return False
    return True


def palabras(x, h):
    producto = 1
    firme = amplia = True
    for i in range(1, h+1):
        if x % 2:
            producto *= 3
        x = paso(x)
        firme &= 2**i <= producto
        amplia &= 2**i < 2*producto
    return firme, amplia


def familia(M, h, aislados, cuentas):
    if h < 15:
        return 0
    l = h-15
    n = 0
    for u in range(2**l):
        a = M//8192+1+u
        x = 6144*a+511
        y = x
        for _ in range(11):
            y = paso(y)
        exigir(y == 177147*a+14762 and y > 16*x, (M, x, y))
        exigir(3*M+1 < 4*x and x in aislados, (M, x))
        if palabras(y, l)[0]:
            exigir(tarda(x, h), (M, x))
            n += 1
    exigir(n == cuentas[l][0], (M, n))
    return n


def controlar(techos, anchos, hasta):
    cuentas = list(arboles(max(max(anchos), max(techos).bit_length()-1, hasta)))
    for h in range(hasta+1):
        a = b = 0
        for x in range(2**h, 2**(h+1)):
            firme, amplia = palabras(x, h)
            exigir(firme <= tarda(x, h) <= amplia, (x, h))
            a += firme
            b += amplia
        exigir((a, b) == cuentas[h][:2], (h, a, b))
    print("Capas diádicas completas de 0 a", hasta)
    for h in anchos:
        print("h", h, "estricta, holgada, acumulada, estricta al peso mínimo", *cuentas[h])
    padre = array("I", [0, 1])
    for M in sorted(set(techos)):
        for a in range(len(padre), M+1):
            padre.append(a)
            anadir(padre, a)
        h = M.bit_length()-1
        minimos = {x for x in range(2, M+1) if padre[x] == x}
        aislados = minimos-{representante(padre, x) for x in range(2, M+1) if padre[x] != x}
        lentos = {x for x in range(1, M+1) if tarda(x, h)}
        n = familia(M, h, aislados, cuentas)
        exigir(n <= len(aislados & lentos) <= len(minimos & lentos)
               <= len(lentos) <= cuentas[h][2], M)
        print("M", M, "h", h, "mínimos >1", len(minimos), "bajan", len(minimos-lentos),
              "pendientes", len(minimos & lentos), "aislados pendientes", len(aislados & lentos),
              "familia", n, "todos pendientes con 1", len(lentos), "cota", cuentas[h][2])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--techos", type=int, nargs="+", required=True)
    parser.add_argument("--anchos", type=int, nargs="+", required=True)
    parser.add_argument("--exhaustivo-hasta", type=int, required=True)
    args = parser.parse_args()
    if min(args.techos) < 1 or min(args.anchos) < 0 or args.exhaustivo_hasta < 0:
        parser.error("Techos positivos y anchos no negativos")
    controlar(args.techos, args.anchos, args.exhaustivo_hasta)


if __name__ == "__main__":
    main()
