"""Contrastar las particiones completas y los bordes del plazo finito."""
import argparse
from array import array

from control_regreso_total import exigir
from control_techo_terminal import anadir, representante
from red_finita import clasificar, conectados, plazos


def controlar(techos, escalas):
    for k in range(1, escalas+1):
        corte = (2*256**k)//9-1
        for M in (corte-1, corte, corte+1):
            i = k+(M > corte)
            L = 128*8**(8*i)//84375**i+257*1024*i
            exigir(plazos(M) == (L, L+8*i), (M, k, i))
    print("Bordes del cambio de escala", 3*escalas)
    for M, x in ((0, 1), (1, 0), (1, 2)):
        try:
            clasificar(M, x)
        except ValueError:
            continue
        raise ArithmeticError((M, x))
    exigir(conectados(16, 7, 15) and not conectados(16, 7, 1), 16)
    exigir(conectados(17, 7, 1) and conectados(13, 13, 1), 17)
    padre = array("I", [0, 1])
    for M in sorted(set(techos)):
        for a in range(len(padre), M+1):
            padre.append(a)
            anadir(padre, a)
        directas = {}
        etiquetas = {}
        maxima = 0
        for x in range(1, M+1):
            r = clasificar(M, x)
            m = representante(padre, x)
            clave = r.componente()
            exigir(directas.setdefault(m, clave) == clave, (M, x, m))
            exigir(etiquetas.setdefault(clave, m) == m, (M, x, clave))
            maxima = max(maxima, r.fecha)
        print("M", M, "componentes", len(directas), "pares ordenados", M*M,
              "máxima fecha de visita o repetición", maxima)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--techos", type=int, nargs="+", required=True)
    parser.add_argument("--escalas", type=int, required=True)
    args = parser.parse_args()
    if min(args.techos) < 1 or args.escalas < 1:
        parser.error("Los parámetros deben ser positivos")
    controlar(args.techos, args.escalas)


if __name__ == "__main__":
    main()
