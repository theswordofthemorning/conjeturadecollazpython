"""Certificar por la red íntegra una flecha de cadena ausente de las visitas ordinarias."""
import argparse
from array import array
from fractions import Fraction

from control_cierre_techo import fuente, valor
from control_regreso_total import exigir, paso
from control_techo_terminal import anadir, representante


def verificar(m, M, plazo):
    padre = array("I", [0, 1])
    pares = {}
    for c in range(2, M+1):
        if c % 24 == 17:
            n = c//24
            s = fuente(n)
            a = representante(padre, s)
            b = representante(padre, 18*n+13)
            if a != b:
                pares[s] = max(a, b)
        padre.append(c)
        anadir(padre, c)
        if c % 24 == 17:
            exigir(representante(padre, s) == min(a, b), (c, s, a, b))
    exigir(representante(padre, m) == m, (M, m))
    nodos = [m]
    while nodos[-1] in pares:
        nuevo = pares[nodos[-1]]
        exigir(nuevo not in nodos and representante(padre, nuevo) == m, nuevo)
        nodos.append(nuevo)
    indices = [valor(x)//36 for x in nodos]
    visitas = []
    x = m
    for i in range(plazo+1):
        if i >= 2 and x % 27 == 20:
            n = x//27
            visitas.append((i, n))
            if 24*n+17 > M:
                break
        x = paso(x)
    else:
        raise ValueError("No apareció evento exterior al plazo elegido")
    exigir(visitas[-1][1] == indices[-1], (visitas, indices))
    faltan = sorted(set(indices)-{v for _, v in visitas})
    print("Mínimo", m, "techo", M)
    print("Nodos", nodos)
    print("Índices incluida la fuente cerrada", indices)
    print("Fechas físicas e índices", visitas)
    print("Índices de flechas sin visita antes de salir", faltan)
    if (m, M) == (176799, 6451649):
        exigir(faltan == [25201], faltan)


def familia(hasta):
    for r in range(8, hasta+1):
        # En 0100 seguido de r unos y 00 se exige que el par final
        # sea múltiplo de cuatro y que el numerador inicial sea entero.
        modulo = 2**(r+6)
        # y+1=3^(r+1)·(27n+26)/2^(r+4) con y≡0 módulo cuatro.
        a = (pow(3, -r-1, 4)*2**(r+4)-26)*pow(27, -1, modulo) % modulo
        for n in (a, a+modulo):
            x = 27*n+20
            bits = ""
            for i in range(r+6):
                exigir(not i or x % 27 != 20, (n, i))
                bits += str(x % 2)
                x = paso(x)
            exigir(bits == "0100"+"1"*r+"00" and x % 27 == 20, (n, r, x))
            k = x//27
            l = (3*n-22)//32
            exigir(l < n < k and fuente(k) == 18*l+13, (r, n, l, k))
    p = Fraction(3**9, 4**13)
    ritmo = Fraction(72632975610420, 10**14)*p
    print("Dos orígenes por longitud desde 8 hasta", hasta)
    print("Masa de la familia infinita", p, "ritmo mínimo por 10^12", int(ritmo*10**12))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--minimo", type=int, required=True)
    parser.add_argument("--techo", type=int, required=True)
    parser.add_argument("--plazo", type=int, required=True)
    parser.add_argument("--racha", type=int, required=True)
    args = parser.parse_args()
    if not 1 < args.minimo <= args.techo or args.plazo < 2 or args.racha < 8:
        parser.error("Se requiere 1 < mínimo ≤ techo, plazo ≥ 2 y racha ≥ 8")
    familia(args.racha)
    verificar(args.minimo, args.techo, args.plazo)


if __name__ == "__main__":
    main()
