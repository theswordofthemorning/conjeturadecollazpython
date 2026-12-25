"""Comprueba la red de mínimos a 373 bits sin usar el bosque del primer cálculo."""

import argparse
from collections import Counter
import gzip
import json
from pathlib import Path


def comprobar(ok, detalle):
    if not ok:
        raise ValueError(detalle)


def leer(ruta):
    with gzip.open(ruta, "rt", encoding="utf-8") as f:
        for linea in f:
            caso, r, tipo, lista = json.loads(linea)
            yield r, {p: (v, d) for m, p, v, d in lista}


def trayectoria(x):
    v = [x]
    for _ in range(929):
        n = v[-1]
        v.append((n+(n & 1)*(2*n+1)) >> 1)
        if v[-1] == 1:
            return v
    raise ValueError(("no llega", x))


def primeras(rutas, pasos):
    # Una nueva visita se une a la anterior en ese lugar. Al pasar de 1
    # se incluyen todas las repeticiones de la vuelta a 1 y a 2.
    sitios = {}
    grafo = {x: set() for x in rutas}
    inicial, final = {}, {}
    for i in range(930):
        cambios = 0
        for x, v in rutas.items():
            z = v[i] if i < len(v) else 2-(i-len(v))%2
            anterior = sitios.get(z)
            sitios[z] = x
            if anterior is None or anterior == x or anterior in grafo[x]:
                continue
            grafo[anterior].add(x)
            grafo[x].add(anterior)
            cambios += 1
        if not cambios:
            continue
        sin_visitar = set(rutas)
        while sin_visitar:
            bloque = [sin_visitar.pop()]
            for x in bloque:
                for y in grafo[x]:
                    if y in sin_visitar:
                        sin_visitar.remove(y)
                        bloque.append(y)
            menor = min(bloque)
            elevado = min(bloque, key=lambda n: (pasos[n], n))
            for z in bloque:
                if z != menor:
                    inicial.setdefault(z, i)
                if z != elevado:
                    final.setdefault(z, i)
    print("Sitios", len(sitios), "máximo", max(sitios))
    comprobar(inicial == final and len(inicial) == len(rutas)-1, "orden de las componentes")
    return inicial


def revisar(lote, mapa):
    etiquetas = {r: f["diferencia"][0] for r, f in leer(mapa)}
    rutas, medidas, pasos = {}, {}, {}
    for r, campos in leer(lote):
        x = campos["minimo373"][1]["x"]
        datos = campos["red373"][1]
        v = trayectoria(x)
        h = len(v)-1
        w = sum(t & 1 for t in v[:-1])
        s = (3**(1245-w)) << h
        pl = campos["esquinas"][1]["cuadrado"]
        comprobar(h == datos["al_uno"] and w == datos["peso"], ("sufijo", x))
        # En cada sufijo z se tiene z*3^w(z)<=2^h(z) porque acaba en 1.
        # Las dos potencias y el límite de las visitas dan R2095.
        comprobar(929 <= h+688 and max(v) < 3**688 and w <= 557 and x*3**w <= 2**h,
                  ("mapa", x))
        comprobar(pl <= 688 and pl <= h and s%6**pl == 0 and x > 10751018, ("período", x))
        rutas[x], pasos[x] = v, s
        medidas[x] = r, pl, datos, campos["balance373"]
    comprobar(len(etiquetas) == len(medidas) == 6800, "poblaciones")
    red = primeras(rutas, pasos)
    estados, cruces = Counter(), Counter()
    for x, (r, pl, datos, (etiqueta, balance)) in medidas.items():
        g = red.get(x)
        dif = None if g is None else pl-g
        pred = "sin_menor" if dif is None else (
            "adelanta" if dif > 0 else "retrasa" if dif < 0 else "empata")
        comprobar(pred == etiqueta and datos["h"] == g and
                  balance == dict(red=g, directo=pl, ventaja=dif), ("fecha", x, g))
        camino, citas = datos["ruta"], datos["citas"]
        comprobar(camino[0] == x and len(citas)+1 == len(camino), ("ruta", x))
        if g is None:
            comprobar(camino == [x] and x == min(rutas), ("mínimo", x))
        else:
            comprobar(camino[-1] < x and pasos[camino[-1]] <= pasos[x], ("extremo", x))
        for a, b, (d, k, z) in zip(camino, camino[1:], citas):
            comprobar(0 <= d <= g and 0 <= k <= g and rutas[a][d] == z == rutas[b][k],
                      ("cita", x, a, b))
        estados[pred] += 1
        if pred == "adelanta":
            cruces[etiquetas[r]] += 1
    print("Resultados", dict(estados), "red adelantada en los mínimos frente al otro lote",
          dict(cruces))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lote", type=Path, required=True)
    p.add_argument("--mapa", type=Path, required=True)
    args = p.parse_args()
    revisar(args.lote, args.mapa)
