"""Control de los dos extremos y todas las esquinas intermedias.

Los cortes ausentes son las celdas máximas fuera de la región afirmativa.
En esas celdas se inspecciona el reloj del visitante por longitud, sin
emplear el procedimiento que encontró los candidatos.
"""

import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import runpy

AQUI = Path(__file__).resolve().parent
F = runpy.run_path(str(AQUI/"contraste_frontera.py"))
R = runpy.run_path(str(AQUI/"contraste_retrasos.py"))
exigir = F["exige"]


def leer(ruta):
    with gzip.open(ruta, "rt") as f:
        for s in f:
            yield json.loads(s)


def perfil(es):
    pares = [[max(d, 16), max(0, p-w-2)] for d, k, y, w, p in es]
    salida = []
    for v in sorted(pares):
        if not salida or v[1] < salida[-1][1]:
            salida.append(v)
    return salida


def mapa(v):
    return [[f["D"], f["b"]] for f in v]


def anterior(r, registro, es, fr):
    exigir(registro["perfil"] == fr and registro["cuadrado"] == perfil(es), ("perfil", r))
    exigir(registro["candidatos"] >= max(len(fr), len(es)), ("candidatos", r))
    return int(registro["cuadrado"] != fr)


def positiva(n, f):
    D, b, d, k, y = f["D"], f["b"], f["d"], f["k"], int(f["y"])
    exigir(0 < y < n and max(16, d) == D, ("orden", n))
    A = 2**D*3**(2+b)
    v, s, w = R["afin"](n, A, d)
    exp = 2+b+w-f["p"]
    exigir(exp >= 0 and (not b or exp == 0), ("peso", n))
    B = 2**(k+D-d)*3**exp
    z, t, p = R["afin"](y, B, k)
    exigir((v, s, w, p) == (z, t, f["w"], f["p"]) and 0 < B <= A, ("identidad", n))


def verificar(esquinas, retrasos, escalones, lote):
    datos = 13, *F["lecturas"](13)
    limite = R["borde"](1652)
    extras = {(r, clave): obj for _, r, _, obs in leer(escalones) for _, clave, _, obj in obs}
    tamanos, tritos = Counter(), Counter()
    perdidas = cortes = 0
    for i, (an, ret, fila) in enumerate(zip(leer(esquinas), leer(retrasos), leer(lote), strict=True), 1):
        r, _, es, _, _, f = an
        caso, padre, tipo, obs = fila
        exigir(ret[:3] == [caso, padre, tipo] == ["P"+str(r), r, "padre"], ("rótulo", r))
        c, bit, nuevo = (u[3] for u in obs)
        perdidas += anterior(r, c, es, perfil(f))
        for nombre, otro in c["otros"]:
            e = extras.pop((r, nombre))
            perdidas += anterior(r, otro, e["esquinas"], mapa(e["perfil"]))
        par = next(g for _, clave, _, g in ret[3] if clave == "tabla243")
        q = bit["q"]
        n = int(bit["x"])
        exigir(n > limite and 0 <= q < 1024 and n == int(par["X"])+q*3**1026*2**16, ("bits", r))
        j = bit["descenso"]
        v, w = F["pasos"](n, j)
        exigir(16 < j <= 26 and min(v[:-1]) == n > v[j] and v[16]%1024 == 0 and w[16] == bit["w"],
               ("caída", r))
        fr = nuevo["lista"]
        escala = mapa(fr)
        exigir(escala[0][0] == 16 and 389 <= escala[0][1] <= 1024 and escala[-1][1] == 0
               and escala[-1][0] <= j, ("extremos", r))
        exigir(nuevo["cuadrado"] == escala and nuevo["candidatos"] >= len(fr), ("proyección", r))
        for regla in fr:
            positiva(n, regla)
        for (D, b), (E, c) in zip(escala, escala[1:]):
            exigir(D < E and b > c, ("no minimal", r))
            J, U = E-1, b+1
            H = J+(3**U).bit_length()-1
            exigir(H <= 1652 and next(F["buscar"](n, v[J], H, datos), None) is None,
                   ("cita inesperada", r, J, H))
            cortes += 1
        tamanos[len(fr)] += 1
        tritos[fr[0]["b"]] += 1
        if i%500 == 0:
            print(i, cortes, flush=True)
    exigir(not extras and sum(tamanos.values()) == 6800, "faltan casos")
    print("Pérdidas anteriores", perdidas, "cortes", cortes, "reglas", tamanos,
          "primera fila", min(tritos), max(tritos), len(tritos))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("esquinas", "retrasos", "escalones", "lote"):
        p.add_argument("--"+k, type=Path, required=True)
    verificar(**vars(p.parse_args()))
