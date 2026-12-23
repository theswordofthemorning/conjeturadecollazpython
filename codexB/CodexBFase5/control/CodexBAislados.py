"""R86. Una subfamilia de viajeros aislados de la red antigua por padre.
Los planos de desvíos sólo hacen falta para los pesos 15 y 16.
"""
import argparse
from collections import Counter
from functools import cache
from pathlib import Path
import re
import runpy

BASE = Path(__file__).resolve().parents[1]
C = BASE / "control"
O = runpy.run_path(str(C/"CodexBRodeos.py"))
B = runpy.run_path(str(C/"CodexBPatrones.py"))
R = runpy.run_path(str(C/"CodexBRelevos.py"))
W, M, T, G, traza, P = (R[n] for n in ("W", "M", "T", "G", "traza", "P"))
CLASES, posicion, vuelta, elige = (O[n] for n in ("CLASES", "posicion", "vuelta", "elige"))
ARCHIVO = BASE / "cruces/CodexBTablaDeAislados.lean"
RESTOS = (BASE / "cruces/CodexBRestosDeEntrada.lean").read_text()
CATORCE, LARGA = (frozenset(map(int, re.findall("[0-9]+",
                 RESTOS.split("def "+nombre+" : List ℕ := [")[1].split("]")[0])))
                 for nombre in ("catorce", "veintiocho"))
OBSTACULOS = {x % 243 for x in CATORCE | LARGA}
assert len(CATORCE) == 58 and len(LARGA) == 5


def meta(r, t):
    g, p = G[r]
    h = p+4
    a = (posicion(g+3**(p+2)*t, h)-12) % vuelta(h)
    assert pow(2, 12+a, 3**h) == traza(P(r, t), 16)[0] % (3**h)
    return (r, t, h-1, a)


def opciones(r):
    return [meta(r, t) for t in range(9) if (3*P(r, t)+1) % 243 not in OBSTACULOS]


@cache
def camino(i, k):
    return elige(*CLASES[i], k)


def testigo(i, g):
    m = 2*3**g[2]
    for k in range(0, 267, 2):
        v = camino(i, k)
        if v and (g[3]-v[0]) % m < v[1]:
            return k
    return 267


def padre(r):
    candidatos = opciones(r)
    if G[r][1] <= 14:
        return candidatos[0]
    k, g = min((max(testigo(i, g) for i in range(len(CLASES))), g) for g in candidatos)
    assert k <= 266
    return g


def casilla(g):
    r, t, h, a = g
    b, p = G[r]
    s = -b*pow(3**(p+2), -1, 4096) % 4096
    inicio = t+9*((s-t)*pow(9, -1, 4096) % 4096)
    x = P(r, inicio)
    f, w = traza(x, 16)
    assert inicio < 4096*9 and f % 4096 == 0 and w == p
    assert traza(x, 28) == (f//4096, p)
    assert f//4096 % (3**(h+1)) == pow(2, a, 3**(h+1))
    assert B["busca"](x) is None
    assert (3*x+1) % 19683 not in CATORCE and (3*x+1) % 6561 not in LARGA
    return inicio


def planes(metas):
    for i, (r, h) in enumerate(CLASES):
        faltan = set(metas)
        grupos = []
        while faltan:
            # Cubrir muchas metas a la vez, prefiriendo la menor antelación.
            mejores = []
            for k in range(0, 267, 2):
                v = camino(i, k)
                if v:
                    b, d = v
                    q = [g for g in faltan if (g[3]-b) % (2*3**g[2]) < d]
                    mejores.append((len(q), -k, b, d, q))
                if mejores and mejores[-1][0] == len(faltan):
                    break
            cuantos, menos, b, d, q = max(mejores)
            assert cuantos
            grupos.append((-menos, b, d-1))
            faltan.difference_update(q)
        yield r, grupos


def lean(metas, tabla):
    def fila(xs):
        return "⟨" + ",".join(map(str, xs)) + "⟩"
    filas = ",\n   ".join(map(fila, metas))
    datos = ",\n   ".join(f"({r},[{','.join(map(fila, grupos))}])" for r, grupos in tabla)
    return f"""import CodexBDesviosPorPadre

/- Codex B · Generado por control/CodexBAislados.py --lean.
   Una meta por padre de peso 15 o 16. Para cada uno de los
   95 cortes hay alternativas que sirven a varias metas. -/
namespace CodexBTablaDeAislados
open CodexBDesviosPorPadre
open CodexBTablaDeRodeos (tabla)
open QuinceMenos (pendientes)
set_option maxRecDepth 85000
set_option maxHeartbeats 400000000
set_option Elab.async false

def metas : List Meta :=
  [{filas}]

def planes : Plan :=
  [{datos}]

theorem cubiertas : tabla.all (cubre metas planes)=true := by decide +kernel
theorem iniciales : pendientes.all (atestigua metas)=true := by decide +kernel
theorem verificadas : datos metas planes :=
  ⟨by decide +kernel,cubiertas,iniciales⟩

end CodexBTablaDeAislados
#print axioms CodexBTablaDeAislados.verificadas"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    selector = p.add_mutually_exclusive_group()
    selector.add_argument("--lean", action="store_true")
    selector.add_argument("--padre", type=int)
    args = p.parse_args()
    if args.padre is not None:
        if args.padre not in W:
            p.error("Se requiere uno de los 6800 padres")
        g = padre(args.padre)
        print(f"P_{g[0]}({casilla(g)} + 2^12*3^2*n)")
        print("Peso en 16", G[g[0]][1], "Modelo de las 39", B["MODELO"][g[0]])
        return
    metas = [padre(r) for r in sorted(W) if G[r][1] > 14]
    tabla = list(planes(metas))
    codigo = lean(metas, tabla)
    if args.lean:
        print(codigo)
        return
    assert ARCHIVO.read_text().strip() == codigo
    print("Metas a 19 y 20 tritos", len(metas))
    print("Cortes, desvíos, antelación máxima",
          len(tabla), sum(len(v) for _, v in tabla), max(k for _, v in tabla for k, _, _ in v))
    print("Desvíos por corte y frecuencia", sorted(Counter(len(v) for _, v in tabla).items()))
    sitios = {g[0]: casilla(g) for g in metas}
    sitios.update((r, casilla(padre(r))) for r in W if G[r][1] <= 14)
    assert sitios.keys() == W
    print("Padres con una subfamilia aislada a 12 bits y dos tritos", len(sitios))
    for r in (27, 111, 871, 6471, 31483, 93951, 65535, 327679):
        print(f"P_{r}({sitios[r]} + 2^12*3^2*n)")


if __name__ == "__main__":
    main()
