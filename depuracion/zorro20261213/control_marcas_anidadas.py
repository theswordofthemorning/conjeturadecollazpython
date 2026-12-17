"""Contraste de las ventanas por ramificación y de las marcas por congruencia."""
import argparse

from control_persistencia import elegido
from control_regreso_total import exigir, hojas, paso
from control_ventana_exacta import calendario, codigo, etiqueta, limite


def prefijos(tope, plazo):
    total = 0
    for x in range(1, tope+1):
        camino, finales = calendario(x, 0, plazo)
        acumuladas = set()
        for h, d in enumerate(finales):
            a = camino[h]
            acumuladas.update(hojas(a))
            leidas = {etiqueta(v//27) for v in camino[2:d+3] if v % 27 == 20}
            if camino[d] in (1, 5):
                leidas.add(1)
            exigir(leidas == acumuladas, (x, h, d, leidas, acumuladas))
            k = ((a-1).bit_length()+1)//2
            exigir(0 <= d-h <= 10*k, (a, d-h, k))
            total += len(leidas)
        if x in (1, 3, 5, 11, 17, 35):
            print(x, finales, sorted(acumuladas))
    print("prefijos", tope*(plazo+1), "incidencias", total)


def anidadas(tope):
    cantidad = 0
    for j in range(tope+1):
        potencia = 32**j
        u = next(u for u in range(207) if (potencia*u) % 207 == 62)
        n = (potencia*u-16)//23
        x = 24*n+17
        l, resto = divmod(x, 9)
        exigir(resto == 2 and elegido(2*l) and x <= 216*potencia, j)
        exigir(5*j+2 <= limite(x), j)
        a = x
        vistos = set()
        for i in range(j+1):
            exigir(a == 24*n+17, (j, i))
            z = paso(paso(paso(a)))
            exigir(z == 27*n+20, (j, i))
            s = etiqueta(n)
            exigir(hojas(16*n+11) == {s} and s not in vistos, (j, i, s))
            vistos.add(s)
            if i == 1:
                exigir(2*s < 6*l and codigo(s) < 2*l, j)
            if i < j:
                a = paso(paso(z))
                m, resto = divmod(9*n-16, 32)
                exigir(resto == 0 and 0 <= m < n, (j, i))
                n = m
        cantidad += len(vistos)
        if j in (0, 1, 2, tope):
            print("j", j, "bits", x.bit_length(), "marcas", len(vistos), "plazo", limite(x))
    print("familias", tope+1, "marcas", cantidad)


def main():
    p = argparse.ArgumentParser()
    for nombre in ("tope", "plazo", "anidamientos"):
        p.add_argument(nombre, type=int)
    args = p.parse_args()
    prefijos(args.tope, args.plazo)
    anidadas(args.anidamientos)


if __name__ == "__main__":
    main()
