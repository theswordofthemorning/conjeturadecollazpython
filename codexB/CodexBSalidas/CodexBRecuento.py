"""Codex B. Contraste de las hipótesis de la iteración con el perfil externo F4-258."""
import argparse
import csv
import hashlib
from collections import Counter
from functools import lru_cache
from pathlib import Path


def tabla(ruta):
    print(ruta.name, hashlib.sha256(ruta.read_bytes()).hexdigest())
    with ruta.open(encoding="utf-8", newline="") as f:
        filas = [{k: int(v) for k, v in r.items()} for r in csv.DictReader(f)]
    mapa = {v["padre"]: v for v in filas}
    assert len(filas) == len(mapa) == 6800
    return mapa


def recorrer(x, n):
    peso = 0
    for _ in range(n):
        if x & 1:
            x = (3*x+1)//2
            peso += 1
        else:
            x //= 2
    return x, peso


@lru_cache(maxsize=None)
def residuo(bits):
    # Deshacer el último paso sobre las clases binarias, sin pedir
    # una preimagen impar positiva de un destino prefijado.
    t = 0
    m = 1
    for b in reversed(bits):
        m *= 2
        t = ((2*t-1)*pow(3, -1, m)) % m if b == "1" else 2*t
    return t


def testigo(x, Z, W, u, palabra):
    m = 1 << len(palabra)
    q = ((residuo(palabra)-Z)*pow(3**(W+u), -1, m)) % m
    y = x + (3**u*q << 389)
    v, p = recorrer(y, 389)
    assert p == W and v == Z + 3**(W+u)*q
    assert (y-x) % (589824*(1 << 373)*3**(u-2)) == 0
    for b in palabra:
        assert v % 2 == int(b)
        v = v//2 if b == "0" else (3*v+1)//2
    return y, v


def programa(cero, a, salidas):
    palabra = "0"*cero + "1"*416
    s = 153
    for _ in range(salidas):
        s += 2-a
        k = 2*s+2
        assert 2**(k-2+s) <= 3**(k-2)
        palabra += "0" + str(a) + "1"*k
        a = 1
    return palabra


def comprueba_error(tope):
    for h in range(1, tope+1):
        extremos = set()
        for x in range(1 << h):
            z, w = recorrer(x, h)
            e = ((z+1) << h) - 3**w*(x+1)
            assert 0 <= e <= 3**(h-1)
            if e == 3**(h-1):
                assert h-w in (1, 2)
                extremos.add(x)
        assert extremos == ({0} if h == 1 else
                            {residuo("0"+a+"1"*(h-2)) for a in "01"})
    print("Errores y extremos verificados hasta h =", tope)


def cotejar(ruta, salidas, tope):
    perfil = tabla(ruta / "racha" / "perfilRacha.csv")
    minimos = tabla(ruta / "minimos373.csv")
    assert set(perfil) == set(minimos)
    comprueba_error(tope)
    print("b | abiertas | ambos | sólo 01 | sólo 00 | padres sólo 00")
    for b in range(15):
        filas = [r for r in perfil.values() if r["finito"] > b]
        c = Counter((r["L416"] > b, r["R416"] > b) for r in filas)
        assert not c[False, False]
        assert all(r["D416"] > b for r in filas)
        excepciones = sorted(r["padre"] for r in filas if r["R416"] <= b)
        print(b, len(filas), c[True, True], c[False, True], c[True, False], excepciones)

    assert [r for r, p in perfil.items() if p["cero"]] == [138399]
    cotas = {}
    casos = Counter()
    ejemplos = {262143, 359143, 576111, 138399, 65535, 458751}
    print("padre | a | salidas | bits bajo padre | tritos | longitud binaria de y")
    for r in sorted(minimos):
        f, p = minimos[r], perfil[r]
        x = f["origen"]
        assert x == r + 589824*f["t"]
        Z, W = recorrer(x, 389)
        H = 389 + p["cero"]
        assert Z%3 and (H, W) >= (389, 246) and W >= H-143
        if H == 390:
            assert Z % 6 == 4
        assert 2**(H+2) <= 3**(W+1) and H+2+9 <= W+1+153
        assert 2**(414+153) <= 3**414
        cotas[H] = min(cotas.get(H, W), W)
        for b in (0, 14):
            if p["finito"] <= b:
                continue
            for a, fila in enumerate(("L416", "R416")):
                if p[fila] <= b:
                    continue
                n = salidas if r in ejemplos else 1
                v = programa(p["cero"], a, n)
                y, final = testigo(x, Z, W, b+2, v)
                assert final%3 == 2
                casos[b] += 1
                if b == 14 and r in ejemplos:
                    print(r, a, n, 373+len(v), b, y.bit_length())
    print("Peso mínimo por H", cotas)
    print("Palabras realizadas por nivel", dict(casos))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidencia", type=Path, required=True)
    parser.add_argument("--salidas", type=int, default=4)
    parser.add_argument("--tope", type=int, default=16)
    args = parser.parse_args()
    if not __debug__ or args.salidas < 1 or args.tope < 1:
        parser.error("Se requieren comprobaciones activas y parámetros positivos")
    cotejar(args.evidencia, args.salidas, args.tope)
