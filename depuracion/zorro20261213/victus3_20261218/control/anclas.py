"""Cotejo físico de los nueve sitios y elección de la profundidad E."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction


def comprobar(limite, hasta):
    sitios = {}
    for h, u in enumerate([3, 15, 15], 1):
        x = u
        for _ in range(h):
            assert x % 2 == 1
            x = (3*x+1)//2
        centro = 3*x+1
        for e, y in enumerate([x, centro, 3*centro+1], -1):
            b = Fraction(99, 100)*Fraction(3, 2)**(h-1)*3**(e+1)
            assert y not in sitios and y <= limite and y < 32*b
            sitios[y] = (h, e, b)
    sumas = defaultdict(Fraction)
    permitidas = []
    mayor = 0
    for origen in range(1, limite+1):
        k = 0
        j = 0
        x = origen
        while x != 1:
            if x in sitios:
                h, e, b = sitios[x]
                g = Fraction(3**j, 2**k)
                assert g*origen <= x
                if g >= b:
                    assert e == -1 and k == j <= h
                    permitidas.append((h, origen, x, k))
                if origen % 2 and k > 0:
                    sumas[h, j-e] += (g/b)**2
            j += x % 2
            x = (3*x+1)//2 if x % 2 else x//2
            k += 1
            assert k <= 4096
        mayor = max(mayor, k)
    print("Orígenes, mayor reloj al uno", limite, mayor)
    print("h origen izquierdo reloj. Llegadas sobre el umbral")
    for entrada in sorted(permitidas):
        print(*entrada)
    print("h E cota_en_millonésimas resto_en_millonésimas")
    for h in range(1, 4):
        resto = sum((y/b)**2 for y, (i, e, b) in sitios.items() if i == h)/limite
        for d in range(h+2, hasta+1):
            cota = sumas[h, d] + resto
            if cota < Fraction(1, 2):
                print(h, d, -(-cota*10**6//1), -(-resto*10**6//1))
                break
        else:
            raise ValueError("Aumentar los topes de la suma")


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("--limite", required=True, type=int)
    p.add_argument("--hasta", required=True, type=int)
    a = p.parse_args()
    comprobar(a.limite, a.hasta)
