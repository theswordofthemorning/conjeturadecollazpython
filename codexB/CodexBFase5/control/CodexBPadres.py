"""Comprueba la interfaz de F4-118/125 y dos construcciones aritméticas.
La opción --reserva reproduce también los dos controles previos de fase 4.
"""

import argparse
from collections import Counter
import csv
import hashlib
from pathlib import Path
import subprocess


DEP = Path(__file__).resolve().parents[3] / "depuracion"
F4 = DEP / "fase4_20261218"
PADRES = DEP / "zorro20261213/padres_tres_20261215.txt"
R118 = F4 / "evidencia/118.csv"
R125 = F4 / "evidencia/125.csv"


def tramo(x, largo):
    w, techo = 0, x
    for _ in range(largo):
        if x % 2:
            x = (3*x + 1) // 2
            w += 1
        else:
            x //= 2
        techo = max(techo, x)
    return x, w, techo


def resta(a, p, u, l, s, d):
    # Una sola solución módulo 2^s 3^d para el parámetro.
    dos, tres = 2**s, 3**d
    i = -a * pow(3**p, -1, dos) % dos
    j = -u * pow(2**l, -1, tres) % tres
    r = i + dos * ((j-i) * pow(dos, -1, tres) % tres)
    return r or dos * tres


def inversa(y, m):
    assert y % 3
    z, largo = y, 0
    for _ in range(m):
        for j in range(1, 5):
            base = 2**j * z - 1
            if base % 3 == 0 and base % 9:
                z = base // 3
                largo += j
                break
        else:
            raise ValueError(("Sin antecesor", z))
    assert largo <= 4*m and tramo(z, largo)[:2] == (y, m)
    return z, largo


def doble(a, destino, peso, k, s):
    # Prueba de las congruencias y la visita. Para tamaños pequeños no
    # se invoca aquí la hipótesis de altura de CodexBReservaCaja.
    h = int(a % 3 == 0)
    z, l = inversa(tramo(a, h)[0], k+h)
    d = 2*(4*(k+1) + 2)
    v = resta(destino+1, peso+k, z+1, l+16-h, s, d)
    for j in (0, 1):
        r = v + 2**s * 3**d * j
        x = a + 2**16 * 3**k * r
        t = z + 2**(l+16-h) * r
        assert (t+1) % 3**d == 0 and x % 589824 == a % 589824
        y = 2**d * ((t+1) // 3**d) - 1
        assert 0 < y < x
        assert tramo(y, d)[:2] == (t, d)
        assert tramo(y, d+l)[0] == tramo(x, h)[0]
        assert tramo(x, 16+s)[1] == peso+s
        assert d+l <= 12*(k+1)+4


def tabla(k, s):
    with PADRES.open(encoding="utf8") as entrada:
        padres = [int(linea.split()[0]) for linea in entrada]
    assert len(set(padres)) == len(padres) == 6800
    assert all(0 < x < 589824 and x % 6 in (1, 3) for x in padres)
    with R118.open(encoding="utf8") as entrada:
        filas = [tuple(map(int, f.values())) for f in csv.DictReader(entrada)]
    with R125.open(encoding="utf8") as entrada:
        rangos = [tuple(map(int, f.values())) for f in csv.DictReader(entrada)]
    assert [f[0] for f in filas] == padres == [f[0] for f in rangos]
    for (r, i, a, destino, w), (_, aa, exceso, pasos, cima) in zip(filas, rangos):
        assert aa == a == r + 589824*i and 0 <= i <= 4
        assert a >= 3 and 11 <= w <= 16 and destino > a
        assert tramo(a, 16)[:2] == (destino, w)
        assert a+exceso == (65536*(destino+1)-1) // 3**w
        assert cima >= destino and pasos >= 16
        doble(a, destino, w, k, s)
    for ruta in (PADRES, R118, R125):
        print(ruta.name, hashlib.sha256(ruta.read_bytes()).hexdigest())
    print("Padres", len(padres))
    print("Representante máximo", max(f[2] for f in filas))
    print("Distribución de t0", sorted(Counter(f[1] for f in filas).items()))
    print("Distribución de W", sorted(Counter(f[4] for f in filas).items()))
    print("Fecha, padres", sorted(Counter(int(r % 3 == 0) for r in padres).items()))
    print("Prueba de la visita y las congruencias en todos los representantes",
          "K", k, "s", s, "j en 0,1")


def especial(c):
    k, s = 4*c+1, 16+2*c
    h = resta(2, k, 2, 2*k, s, k)
    assert h % 3 == 1
    x = 1 + 3**k * h
    t = 1 + 4**k * h
    y = 2**k * ((t+1) // 3**k) - 1
    assert 0 < y < x and x % 589824 == 524287
    assert tramo(y, k)[:2] == (t, k)
    assert tramo(t, 2*k)[:2] == (x, k)
    assert tramo(y, 3*k)[2] > c*x
    assert tramo(x, s)[1] == s and tramo(x, s)[0] > c*x
    print(c, x, y, 3*k, tramo(y, 3*k)[2])


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reserva", action="store_true")
    p.add_argument("--tritos", type=int, default=4)
    p.add_argument("--bits", type=int, default=9)
    p.add_argument("--factores", type=int, nargs="+", default=[1, 2, 4, 8, 16])
    a = p.parse_args()
    if not __debug__ or a.tritos < 2 or a.bits < 1 or min(a.factores) < 1:
        raise ValueError("Se requieren controles, K≥2, s≥1 y C≥1")
    if a.reserva:
        subprocess.run(["bash", str(F4 / "control/comprobarReserva.sh"), "representantes"],
                       check=True)
    tabla(a.tritos, a.bits)
    print("Padre 524287. Columnas C, x, y, pasos, máximo del visitante")
    for c in a.factores:
        especial(c)


if __name__ == "__main__":
    principal()
