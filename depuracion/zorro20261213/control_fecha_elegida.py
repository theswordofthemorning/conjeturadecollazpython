"""Construcción por inversas modulares y contraste con las ramas del prefijo."""
import argparse
from math import gcd

from control_derechas import elegido
from control_fibra_total import indice
from control_primer_codigo import marca
from control_regreso_total import exigir, hojas, paso
from reloj_terminales import recorrido


def comprobar(D, j):
    k, r = divmod(D, 3)
    a, b = 3**(r+3), 4**(k+16)
    c = 2**(r+3)*8**k
    d = 7*3**r+2**(r+1)
    exigir(gcd(c, a) == gcd(3**(2*k+1), b) == gcd(b, a) == 1, (D, j))
    t0 = d*pow(c, -1, a) % a
    t1 = pow(3**(2*k+1), -1, b)
    t = t1+b*((t0-t1)*pow(b, -1, a) % a)
    if t < 8:
        t += a*b
    t += a*b*j
    p, resto = divmod(c*t-d, a)
    w = 2*p+1
    exigir(resto == 0 and elegido(w) and (3**(2*k+1)*t-1) % b == 0, (D, j))
    x = 81*p+20
    exigir(9*indice(w)+2 == x, w)
    z = 8**k*t
    a = x
    anteriores = set()
    for i in range(D):
        if i >= r and (i-r) % 3 == 0:
            exigir(a == 24*z-7 and z % 8 == 0, (D, j, i))
            z = 9*(z//8)
        anteriores.update(hojas(a))
        a = paso(a)
    exigir(a == 24*9**k*t-7, (D, j))
    exigir(all(marca(s) >= w for s in anteriores), (D, j))
    actuales = hojas(a)
    exigir(min(marca(s) for s in actuales) < w, (D, j))
    b = 18*9**k*t-5
    for _ in range(k+16):
        exigir(b > 1 and b % 4 == 1, b)
        b = (3*b+1)//4
    exigir(18*b < 27*w and hojas(b) <= actuales, b)
    exigir(set(recorrido(x, D)[0]) == anteriores | actuales, (D, j))
    return p


def retraso(m):
    k = 14+18*m
    p, r = divmod(16*8**k-25, 81)
    h = p.bit_length()-1
    exigir(h == 3*k-3 and r == 0 and elegido(2*p+1), m)
    x = 81*p+20
    etiquetas = recorrido(x, h+3)[0]
    exigir(all(marca(s) >= 2*p+1 for s in etiquetas), m)
    a = x
    for _ in range(h+4):
        exigir(all(marca(s) >= 2*p+1 for s in hojas(a)), m)
        a = paso(a)
    exigir(a == 24*9**k-7, m)
    return h, len(etiquetas)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--hasta", type=int, required=True)
    p.add_argument("--cantidad", type=int, required=True)
    p.add_argument("--retrasos", type=int, required=True)
    args = p.parse_args()
    if args.hasta < 0 or min(args.cantidad, args.retrasos) < 1:
        p.error("plazo no negativo y cantidades positivas")
    for D in range(args.hasta+1):
        indices = [comprobar(D, j) for j in range(args.cantidad)]
        exigir(all(a < b for a, b in zip(indices, indices[1:])), D)
        if D < 6 or D == args.hasta:
            print("fecha", D, "primer índice probado", indices[0])
    print("pares comprobados", (args.hasta+1)*args.cantidad)
    for m in range(args.retrasos):
        h, longitud = retraso(m)
        print("m", m, "altura", h, "hojas hasta h+3", longitud)


if __name__ == "__main__":
    main()
