"""Una sola visita al destino para cada presupuesto de tritos (R2128).

Contrastar la frontera por diferencias de relojes en las muestras previas.
Se proyectan las reglas de retrasos a fecha 16 y se reservan diez bits
para la caída a más tardar en 26. Todo el cálculo es entero.
"""

import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import runpy

AQUI = Path(__file__).resolve().parent
MOTOR = runpy.run_path(str(AQUI/"destino.py"))
V = 1026
PASO = 2**16*3**V


def exigir(valor, motivo):
    if not valor:
        raise ValueError(motivo)


def leer(ruta):
    with gzip.open(ruta, "rt", encoding="utf-8") as f:
        for linea in f:
            yield json.loads(linea)


def tritos(d, k):
    """Primer b>=0 con 2^k < 2^d 3^(2+b)."""
    if k <= d:
        return 0
    a, z = 0, k-d
    c = 1 << (k-d)
    while a < z:
        i = (a+z)//2
        if 3**(2+i) > c:
            z = i
        else:
            a = i+1
    return a


def reglas(puntos):
    """Cambiar de d al plazo max(d,16) y de k a la diferencia k-d."""
    lista = []
    for d, k, y, w, p in sorted(puntos, key=lambda s: (max(16, s[0]), s[1]-s[0], s)):
        b = tritos(d, k)
        if not lista or b < lista[-1]["b"]:
            exigir(b == max(0, p-w-2), ("precio", d, k, y, w, p))
            lista.append(dict(D=max(16, d), b=b, d=d, k=k, y=str(y), w=w, p=p))
    return lista


def cuestion(lista):
    return [(v["D"], v["b"]) for v in lista]


def cotejar(x, anterior, tope, datos):
    es, puntos = MOTOR["calcula"](x, 721, tope, datos)
    por_diferencia = cuestion(reglas(puntos))
    exigir(por_diferencia == anterior, ("otra frontera", x, anterior, por_diferencia))
    cuadrado = cuestion(reglas(es))
    return dict(perfil=por_diferencia, cuadrado=cuadrado, candidatos=len(puntos))


def proyectar(x):
    """Escoger q sin alterar los 1024 tritos para que 1024 divida T^16."""
    z, w = x, 0
    for _ in range(16):
        w += z & 1
        z = MOTOR["T"](z)
    return -z*pow(3**(w+V), -1, 1024) % 1024


def arriba(r, g, datos):
    origen = int(g["X"])
    q = proyectar(origen)
    x = origen+PASO*q
    y = int(g["Y"])+(q << (g["k"]+15))
    v, w = MOTOR["primera"](x, 26)
    exigir(x%589824 == r and 16 < len(v)-1 <= 26 and v[16]%1024 == 0, ("bits", r))
    a, p = y, 0
    for _ in range(g["k"]):
        p += a%2
        a = MOTOR["T"](a)
    exigir(0 < y < x and a == v[1] and p == V+1, ("regla en uno", r))
    # Existe una regla a fecha 1 y reloj k*. Un competidor que mejore
    # la diferencia a una fecha propia d<26 tiene k-d < k*-1.
    tope = g["k"]+25
    es, candidatos = MOTOR["calcula"](x, tope, 26, datos)
    fr = reglas(candidatos)
    exigir(fr[0]["D"] == 16 and 388 < fr[0]["b"] <= 1024, ("primera fila", r))
    exigir(fr[-1]["b"] == 0 and fr[-1]["D"] <= 26, ("última regla", r))
    return dict(q=q, x=str(x), descenso=len(v)-1, w=w[16]), dict(
        lista=fr, candidatos=len(candidatos), cuadrado=cuestion(reglas(es)))


def mediciones(esquinas, retrasos, escalones, datos):
    mas = {}
    for _, r, _, muestras in leer(escalones):
        mas[r] = [(k, cotejar(int(g["x"]), cuestion(g["perfil"]), 1024, datos))
                  for _, k, _, g in muestras]
    for un, dos in zip(leer(esquinas), leer(retrasos), strict=True):
        r, x, _, _, _, fr = un
        caso, padre, tipo, obs = dos
        exigir(padre == r and tipo == "padre" and caso == "P"+str(r), ("rótulo", r))
        anterior = [(max(16, d), max(0, p-w-2)) for d, k, y, w, p in fr]
        c = cotejar(x, anterior, 688, datos)
        c["otros"] = mas.pop(r, [])
        bit, mapa = arriba(r, next(g for _, k, _, g in obs if k == "tabla243"), datos)
        medidas = [
            (13, "reloj", "coincide", c),
            (1, "diez_bits", "caida", bit),
            (14, "plano26", "certificado", mapa),
        ]
        yield [caso, r, tipo, medidas]
    exigir(not mas, "Faltan ensayos de inserción")


def generar(esquinas, retrasos, escalones, salida):
    datos = MOTOR["tabla"]()
    histograma, pisos = Counter(), Counter()
    n = cambios = previos = casos = perdidos = 0
    with salida.open("xb") as s:
        with gzip.GzipFile(filename="", fileobj=s, mode="wb", compresslevel=6, mtime=0) as z:
            for fila in mediciones(esquinas, retrasos, escalones, datos):
                z.write((json.dumps(fila, separators=(",", ":"))+"\n").encode())
                medicion = fila[-1]
                c, a = medicion[0][-1], medicion[-1][-1]
                for e in [c]+[v for k, v in c["otros"]]:
                    previos += len(e["perfil"])
                    casos += 1
                    perdidos += e["perfil"] != e["cuadrado"]
                fr = a["lista"]
                cambios += a["cuadrado"] != cuestion(fr)
                histograma[len(fr)] += 1
                pisos[fr[0]["b"]] += 1
                n += 1
                if n%500 == 0:
                    print(n, histograma, (min(pisos), max(pisos)), flush=True)
    exigir(n == 6800 and casos == 6808, ("filas", n, casos))
    print("Anteriores", casos, previos, "con pérdidas por el cuadrado", perdidos)
    print("Nuevos", n, histograma, "extremos de coste", min(pisos), max(pisos),
          "distintos", len(pisos), "cambios por el cuadrado", cambios)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--esquinas", type=Path, required=True)
    p.add_argument("--retrasos", type=Path, required=True)
    p.add_argument("--escalones", type=Path, required=True)
    p.add_argument("--salida", type=Path, required=True)
    args = p.parse_args()
    generar(args.esquinas, args.retrasos, args.escalones, args.salida)
