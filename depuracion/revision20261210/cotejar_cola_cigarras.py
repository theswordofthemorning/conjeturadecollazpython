"""Compara el reloj de Cigarras por enteros y por estados, y comprueba sus lemas locales."""
import argparse
from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "revision20261209"))
from contar_salidas import hijos, paso


def por_estados(g, d, h):
    poblacion = Counter({(g, d): 1})
    salidas = 0
    for _ in range(h):
        siguientes = Counter()
        salidas *= 2
        for (nivel, aditivo), masa in poblacion.items():
            if nivel == 0 and aditivo % 2:
                salidas += 2 * masa
            for estado in hijos(nivel, aditivo):
                siguientes[estado] += masa
        poblacion = siguientes
    return poblacion[0, 0], salidas


def por_parejas(g, d, h):
    total = 1 << h
    fusiones = salidas = 0
    for x in range(abs(d) + 1, abs(d) + 1 + total):
        y = 3**g * x + d
        cuenta_x, cuenta_y = 0, g
        for _ in range(h):
            salidas += cuenta_x == cuenta_y and (x - y) % 2 == 1
            cuenta_x += x % 2
            cuenta_y += y % 2
            x, y = paso(x), paso(y)
        fusiones += x == y and cuenta_x == cuenta_y
    return fusiones, salidas


def valoracion(z):
    return (z & -z).bit_length() - 1


def espera(i, d):
    e = valoracion(3**i - 1)
    if d == 0 or valoracion(d) >= e:
        return e + 2
    return valoracion(d) + 1


def cotejar_estancias(tope):
    revisados = 0
    suma = 0
    for i in range(1, tope + 1):
        e = valoracion(3**i - 1)
        assert e == 1 + int(i % 2 == 0) + valoracion(i)
        suma += e + 2
        assert 2 * suma <= 9 * i
        for d in range(-2 ** (e + 1), 2 ** (e + 1) + 1):
            sucesores = hijos(i, d)
            if d % 2:
                assert espera(i, d) == 1
                assert {nivel for nivel, _ in sucesores} == {i - 1, i + 1}
            else:
                assert all(nivel == i for nivel, _ in sucesores)
                assert 2 * espera(i, d) == 2 + sum(espera(i, z) for _, z in sucesores)
            revisados += 1
    return revisados


def cotejar_reflexion(h):
    for g in range(1, h + 2):
        vivos = Counter({g: 1})
        for plazo in range(h + 1):
            masa = sum(comb(plazo, j) for j in range(plazo + 1) if -g < 2*j-plazo <= g)
            assert masa == sum(vivos.values())
            if g == 1:
                assert masa == comb(plazo, plazo // 2)
            siguientes = Counter()
            for i, cuenta in vivos.items():
                if i > 1:
                    siguientes[i - 1] += cuenta
                siguientes[i + 1] += cuenta
            vivos = siguientes


def cotejar_reloj_clasico(k):
    j = k // 2
    ausentes = 2**k
    for n in range(2**k - 1):
        x, y = n, n + 1
        div_x = div_y = 0
        visito_uno = x == 1 or y == 1
        for _ in range(k):
            div_x += x % 2 == 0
            div_y += y % 2 == 0
            x = x // 2 if x % 2 == 0 else 3*x+1
            y = y // 2 if y % 2 == 0 else 3*y+1
            visito_uno |= x == 1 or y == 1
            if x == y:
                ausentes -= div_x == div_y and not visito_uno
                break
    fusion_k, _ = por_estados(0, 1, k)
    fusion_j, _ = por_estados(0, 1, j)
    assert 2**k - fusion_k <= ausentes <= 2**(k-j) * (2**j - fusion_j) + 2**j + 2
    return ausentes


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--horizonte", type=int, required=True)
    p.add_argument("--nivel", type=int, required=True)
    args = p.parse_args()
    if args.horizonte < 2 or args.nivel < 1:
        p.error("Se requieren horizonte≥2 y nivel positivo.")
    print("Identidades de espera exacta:", cotejar_estancias(args.nivel), "estados.")
    cotejar_reflexion(args.horizonte)
    print("Reflexión comparada con recuento directo del paseo hasta", args.horizonte, "cambios.")
    for g, d in [(0, 0), (0, 1), (0, -3), (0, 4), (0, 17), (1, 0), (1, -5), (3, 7), (8, 2)]:
        for h in sorted({0, 1, 3, args.horizonte // 2, args.horizonte}):
            fusion, salidas = por_parejas(g, d, h)
            assert (fusion, salidas) == por_estados(g, d, h)
            if g == 0 and d != 0:
                assert 2**h - fusion >= comb(h, h // 2)
        print(f"g={g}, d={d}, h={h}: sin fusión {2**h-fusion}/{2**h}, E[M_h]={Fraction(salidas, 2**h)}.")
    for k in range(2, args.horizonte + 1):
        ausentes = cotejar_reloj_clasico(k)
    print(f"Reloj clásico literal cotejado hasta k={k}: {ausentes} ausentes de {2**k}.")
