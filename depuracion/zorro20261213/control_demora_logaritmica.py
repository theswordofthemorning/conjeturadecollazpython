"""Contraste de las escalas por búsqueda directa y dos lecturas del prefijo."""
import argparse

from control_derechas import elegido
from control_primer_codigo import marca
from control_regreso_total import exigir, hojas, paso
from reloj_terminales import recorrido


def barrer(j):
    base = 2**j
    modulo = 256*base
    soluciones = [m for m in range(base, 17*base)
                  if 17*pow(9, 4+18*m, modulo) % modulo == 1]
    exigir(len(soluciones) == 1, (j, soluciones))
    return soluciones[0]


def contrastar(m, j):
    k = 3+18*m
    p, r = divmod(16*8**k*17-25, 81)
    w = 2*p+1
    h = p.bit_length()-1
    n = 9**k*17
    exigir(r == 0 and elegido(w) and h == 3*k+1, (m, j, h))
    H = h+8+j
    exigir(H >= h+h.bit_length()-2, H)
    x = 81*p+20
    a = x
    union = set()
    borde = hojas(24*n-7)
    s = (9*n-3)//2
    exigir(16*n-5 in borde and len(borde) == 2 and
           borde <= {16*n-5, s, s//2}, (m, j))
    for i in range(H+1):
        actuales = hojas(a)
        if i == h:
            exigir(a == 24*n-7, i)
        if i >= h:
            exigir(actuales <= borde, i)
        if i >= h+5:
            exigir((a+1) % 2**(H-i+3) == 0, i)
        union.update(actuales)
        a = paso(a)
    lista, _, _ = recorrido(x, H)
    exigir(union == set(lista) and min(map(marca, union)) == w, (m, j))
    hojas.cache_clear()
    return H, len(union), 'entera' if s in borde else 'mitad'


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--hasta", type=int, required=True)
    p.add_argument("--prefijos", type=int, required=True)
    args = p.parse_args()
    if not 0 <= args.prefijos <= args.hasta:
        p.error("se requiere 0 ≤ prefijos ≤ hasta")
    for n, derecha in ((57, 127), (153, 687)):
        a = 24*n-7
        borde = hojas(a)
        exigir(borde == {16*n-5, derecha}, n)
        for _ in range(5):
            a = paso(a)
            exigir(hojas(a) <= borde, n)
        print("borde de cinco pasos", n, "hoja derecha", derecha)
    for j in range(args.hasta+1):
        m = barrer(j)
        h = 10+54*m
        exigir(54*2**j <= h < 2**(j+10), (j, h))
        print("j", j, "m", m, "altura", h)
        if j <= args.prefijos:
            H, total, rama = contrastar(m, j)
            print("plazo", H, "hojas", total, "rama derecha", rama)


if __name__ == "__main__":
    main()
