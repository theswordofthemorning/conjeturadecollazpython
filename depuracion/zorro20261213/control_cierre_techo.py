"""Conexión crítica por uniones y por órbita de la lista terminal."""
import argparse
from array import array

from control_regreso_total import exigir
from control_techo_terminal import anadir, representante


def valor(a):
    a += 1
    potencia = a & -a
    return 3**(potencia.bit_length()-1)*(a//potencia)


def destino(n):
    x = 18*n+13
    while x > 1:
        if x % 3 == 2:
            x = (2*x-1)//3
        elif x % 4 == 1:
            x = (3*x+1)//4
        elif x % 2 == 0 or valor(x) % 4 == 1:
            x //= 2
        else:
            F = valor(x)
            exigir(F % 36 == 27, (n, x, F))
            return F//36
    return None


def fuente(n):
    a = 36*n+27
    while a % 3 == 0:
        a = (a//3)*2
    return a-1


def controlar(hasta):
    padre = array("I", [0, 1])
    cierres = escapan = uno = maximo = indice = 0
    salidas = []
    for n in range(hasta+1):
        for a in range(len(padre), 24*n+17):
            padre.append(a)
            anadir(padre, a)
        s = fuente(n)
        d = 18*n+13
        igual = representante(padre, s) == representante(padre, d)
        k = destino(n)
        saltos = 1
        while k is not None and k < n:
            k = salidas[k]
            saltos += 1
        exigir(igual == (k == n), (n, s, d, k))
        if k is None:
            exigir(representante(padre, d) == 1, (n, s, d))
            uno += 1
        elif k > n:
            exigir(fuente(k) < 24*n+17 and
                   representante(padre, d) == representante(padre, fuente(k)), (n, s, d, k))
            escapan += 1
        else:
            cierres += 1
        # Una componente que ya cerró se trata como absorbente.
        salidas.append(None if k == n else k)
        if saltos > maximo:
            maximo, indice = saltos, n
        if n in (0, 1, 2, 10, 100, 1000, 10000, hasta):
            print("Hasta n", n, "a 1", uno, "a índice mayor", escapan,
                  "cierres", cierres, "máximo de consultas", maximo, "en", indice)
        if igual:
            print("Conexión crítica en", n)
            break


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    args = parser.parse_args()
    if args.hasta < 0:
        parser.error("Se requiere un índice no negativo")
    controlar(args.hasta)


if __name__ == "__main__":
    main()
