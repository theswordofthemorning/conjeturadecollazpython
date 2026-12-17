"""Recuento incremental por bajadas y contraste por valoraciones para cada M."""
import argparse
from array import array

from control_regreso_total import exigir
from control_techo_terminal import anadir


def es_terminal(a):
    if a % 12 not in (3, 7):
        return False
    potencia = (a+1) & -(a+1)
    r = potencia.bit_length()-1
    return ((a+1)//potencia * (-1)**r) % 4 == 3


def controlar(hasta):
    padre = array("I", [0, 1])
    componentes = 1
    terminales = fusiones = 0
    for a in range(1, hasta+1):
        if a > 1:
            padre.append(a)
            uniones, n = anadir(padre, a)
            exigir(es_terminal(a) == (n is not None), (a, n))
            terminales += es_terminal(a)
            componentes += 1-uniones
            fusiones += uniones == 2
        esperadas = 1+terminales-(a+7)//24
        exigir(componentes == esperadas, (a, componentes, esperadas))
        exigir(fusiones == (a+7)//24, (a, fusiones))
        if a & (a-1) == 0 or a in (7, 16, 17, 18, hasta):
            print("M", a, "terminales >1", terminales, "fusiones", fusiones,
                  "componentes", componentes)
    print("Techos con igualdad", hasta)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    args = parser.parse_args()
    if args.hasta < 1:
        parser.error("Se requiere un techo positivo")
    controlar(args.hasta)


if __name__ == "__main__":
    main()
