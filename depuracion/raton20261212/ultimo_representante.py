"""Clases equilibradas con origen impar uniforme. Controles de ULTIMO_REPRESENTANTE.md."""

import argparse
from collections import Counter
from fractions import Fraction
from math import comb

from alcance_doce import clases, masa_exacta, plazo
from cotejar_tres_unos import caminar, paso
from salida_doce import llegadas, por_pares


def clase(q, h):
    """Comparar una familia entera a tiempo h, por iteración sobre enteros."""
    base = q * pow(3, 1-h, 2**h) % 2**h
    fin, s = caminar(base*3**(h-1)-1, h)
    return tuple(t for t in range(1-h, h)
                 if caminar(base*3**(h-1-t)-1, h) == (fin, s+t))


def cota(h):
    """Esperanza del máximo del paseo de h-1 signos, por dos cuentas."""
    n = h-1
    caminos = Counter({(0, 0): 1})
    for _ in range(n):
        siguiente = Counter()
        for (x, m), cuenta in caminos.items():
            siguiente[x+1, max(x+1, m)] += cuenta
            siguiente[x-1, m] += cuenta
        caminos = siguiente
    suma = sum(m*valor for (x, m), valor in caminos.items())
    assert suma == sum(comb(n, k)*(abs(2*k-n)-int(2*k > n)) for k in range(n+1))
    return Fraction(suma, 2**n)


def contar(h):
    total = 2**(h-1)
    ultimos = fallos = tamano = 0
    masas = Counter()
    inversas = Counter()
    tabla = dict(por_pares(h))
    for q, indices in tabla.items():
        assert indices == clase(q, h)
        if h >= 2:
            assert (1 if q % 4 == 1 else -1) in indices
            assert (max(indices) < 2) == (not any(t > 0 and t % 2 == 0 for t in indices))
        for t in indices:
            movida = tabla[q*pow(3, -t, 2**h) % 2**h]
            assert movida == tuple(j-t for j in indices)
        tamano += len(indices)
        inversas[len(indices)] += 1
        ultimos += int(max(indices) == 0)
        fallos += int(max(indices) < 2)
        masas.update(indices)
    if h >= 2:
        assert fallos == 2*ultimos
    assert ultimos == sum(Fraction(n, k) for k, n in inversas.items())
    for d in range(1, h):
        assert masas[d] == masas[-d] == total * masa_exacta(d, h)
    assert tamano <= total * (1+2*cota(h))
    assert fallos >= ultimos and ultimos*tamano >= total**2
    print(f"h={h}, impares={total}, últimos={ultimos}, sin d≥2={fallos}, suma de tamaños={tamano}")


def fisico(r, margen):
    """Revisar los sitios reales y el precio de construir el testigo."""
    a = 10*r+4*margen+6
    modulo = 2**(a+r)
    divisor = 3**max(0, margen-13)
    escala = pow(9**6*divisor, -1, modulo)
    ventanas = [(k, q, d) for d in range(2, r)
                for k, q in clases(d, min(r, plazo(d)-6+margen))]
    exitos = 0
    for resto in range(1, 2**r, 2):
        q = resto * pow(3, -a, 2**r) % 2**r
        u = (2**a*q-1594319)*escala % modulo * divisor
        x = 786427+8**6*u
        y = 1594319+9**6*u
        q, residuo = divmod(y, 2**a)
        assert not residuo and q % 2
        Q = q*3**a
        assert Q % 2**r == resto
        assert caminar(x, 18+a) == (Q-1, 12+a)
        sitio = Q-1
        tocado = False
        for i in range(1, r+1):
            sitio = paso(sitio)
            ds = [d for k, c, d in ventanas if k == i and resto % 2**k == c]
            for d in ds:
                g = max(0, i-d-margen)
                m = 2**(a-d-g)*3**g*q-1
                j = a-d-g+i
                assert 0 < m < x and j <= a+margen and caminar(m, j)[0] == sitio
            if not tocado:
                assert bool(ds) == bool(llegadas(sitio, x, a+margen)[0])
                tocado = bool(ds)
        exitos += tocado
    print(f"R={r}, B={margen}, a={a}, 3^{max(0,margen-13)} divide u, éxitos={exitos}/{2**(r-1)}")


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--altura", type=int, required=True)
    argumentos.add_argument("--fisico", type=int, required=True)
    opciones = argumentos.parse_args()
    if not __debug__ or min(vars(opciones).values()) < 1:
        raise ValueError("Se requieren las aserciones de Python y parámetros positivos")
    for h in range(1, opciones.altura+1):
        contar(h)
    for b in (0, 6, 12, 13, 18):
        fisico(opciones.fisico, b)


if __name__ == "__main__":
    ejecutar()
