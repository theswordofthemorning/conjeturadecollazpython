"""Dos fechas desde orígenes distintos. Inversas modulares y ramas completas."""
import argparse

from control_derechas import elegido
from control_primer_codigo import marca
from control_regreso_total import exigir, hojas, paso
from reloj_terminales import recorrido


def parametros(D, a):
    k, r = divmod(D, 3)
    m = 3**(a+3)
    p0 = (7*3**a*pow(2, -a-2, m)-1)*pow(4, -1, m) % m
    ternario = m*3**(r+3)
    binario = 4**(k+16)
    c = 2**(r+3)*8**k
    d = (27*p0+7)*3**r+2**(r+1)
    t0 = d*pow(c, -1, ternario) % ternario
    t1 = pow(3**(2*k+1), -1, binario)
    t = t1+binario*((t0-t1)*pow(binario, -1, ternario) % ternario)
    if t < 8:
        t += binario*ternario
    p, resto = divmod(c*t-7*3**r-2**(r+1), 3**(r+3))
    exigir(resto == 0 and p % m == p0 and elegido(2*p+1), (D, a))
    return p


def comprobar(p, a, D):
    u, resto = divmod(4*p+1, 3**a)
    q, r = divmod(2**(a+2)*u-7, 27)
    exigir(resto == r == 0 and u % 3 and 0 <= q < p and elegido(2*q+1), (a, D))
    x = 81*p+20
    b = 81*q+20
    for _ in range(a+1):
        b = paso(b)
    exigir(b == 72*p+17 and hojas(54*p+13) <= hojas(x) & hojas(b), (a, D))
    if D > 0:
        exigir(min(hojas(x)) >= 54*p+13, (a, D))
    anteriores = set()
    y = x
    for _ in range(D):
        anteriores.update(hojas(y))
        y = paso(y)
    exigir(all(marca(s) >= 2*p+1 for s in anteriores), (a, D))
    exigir(min(map(marca, hojas(y))) < 2*p+1, (a, D))
    exigir(set(recorrido(x, D)[0]) == anteriores | hojas(y), (a, D))
    hojas.cache_clear()
    return q


def ejemplo():
    p = 39
    q = comprobar(p, 0, 21)
    x = 81*p+20
    comunes = hojas(x)
    for l in range(p+1):
        for y in (9*l+2, 81*l+20):
            if y != x:
                exigir(not comunes & hojas(y), (l, y))
    b = paso(81*q+20)
    exigir(comunes & hojas(b) == {2119} and q == 23, q)
    y = x
    for _ in range(21):
        y = paso(y)
    exigir(y == 809 and 303 in hojas(y) and marca(303) == 23, y)
    print("ejemplo", p, q, "hoja compartida", 2119, "fecha de red", 1,
          "fecha propia", 21, "hoja menor", 303, "código", 23)


def escala(j, recorrer):
    modulo = 2**(j+8)
    m = next(12+27*i for i in range(2**j, 17*2**j)
             if 17*pow(9, 4+18*(12+27*i), modulo) % modulo == 1)
    k = 3+18*m
    h = 3*k+1
    exigir(1458*2**j <= h < 2**(j+15) and 17*pow(8, k, 2187) % 2187 == 199, j)
    print("escala", j, "altura", h, "plazo sin bajada propia", h+j+8)
    if recorrer:
        p, r = divmod(16*8**k*17-25, 81)
        q = (16*p-3)//27
        exigir(r == 0 and p % 27 == 12 and p.bit_length()-1 == h, j)
        x = 81*p+20
        exigir(hojas(x) & hojas(paso(81*q+20)) == {54*p+13}, j)
        s = recorrido(x, h+j+8)[0]
        exigir(min(map(marca, s)) == 2*p+1, j)
        print("lista comprobada", len(s), "hojas y contacto en un paso")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--fecha", required=True, type=int)
    p.add_argument("--exponente", required=True, type=int)
    p.add_argument("--escala", required=True, type=int)
    p.add_argument("--listas", required=True, type=int)
    args = p.parse_args()
    if min(args.fecha, args.exponente, args.listas) < 0 or args.listas > args.escala:
        p.error("límites no negativos y listas ≤ escala")
    ejemplo()
    for D in range(args.fecha+1):
        for a in range(args.exponente+1):
            comprobar(parametros(D, a), a, D)
    print("pares fecha y exponente", (args.fecha+1)*(args.exponente+1))
    for j in range(args.escala+1):
        escala(j, j <= args.listas)


if __name__ == "__main__":
    main()
