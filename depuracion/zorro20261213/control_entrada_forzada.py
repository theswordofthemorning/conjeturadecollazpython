"""Contraste por ramas, tamaño inicial y entradas desde una componente menor."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path

from control_persistencia import elegido, fin, valor
from control_regreso_total import exigir, hojas, paso
from control_terceros import bajar
from control_transicion import enteros
from control_ventana_exacta import calendario, etiqueta


def ejemplos():
    for v, L, esperadas in [(766, 384, {2299, 2587}), (219, 110, {1659, 1867, 5899})]:
        exigir(hojas(valor(v)) == esperadas and elegido(v), v)
        exigir([u for u in range(2*L) if hojas(valor(u)) & esperadas] == [v], v)
        print("aislado", v, L, valor(v), *sorted(esperadas))


def huella(x, H):
    camino, limites = calendario(x, H, 0)
    d = limites[0]
    exigir(camino[d] not in (1, 5), x)
    return {etiqueta(a//27) for a in camino[2:d+3] if a % 27 == 20}


def analizar(base, datos, nuevas, h):
    L, H = 2 << h, 6*h//5
    grupos = {}
    minimos = {}
    cuenta = Counter()
    for s, w, m, _, cantidad, *_ in enteros(base/f"base{h}"):
        if s != 1:
            grupos[s] = m, cantidad
            minimos[m] = w
    etiquetas = defaultdict(set)
    bloqueados = {}
    for v, s, _, ini, propia, completa, fisicas, _, _ in enteros(datos/f"extremos{h}"):
        m, _ = grupos[s]
        x = valor(v)
        if v == minimos[m] and L <= v < 2*L:
            testigos = list(bajar(x))
            exigir(ini == len({t for t, _ in testigos}) <= 2+v%2, (v, x))
            exigir(all(2*t >= 3*v and (t % 3 != 1 or t >= 3*v+1) for t, _ in testigos), v)
            cuenta[f"{v%2}_{ini}"] += 1
        antiguas = huella(x, H)
        exigir(len(antiguas) == propia, v)
        etiquetas[m].update(antiguas)
        if completa-fisicas >= 4:
            bloqueados[v] = m, completa-fisicas
    for m, cantidad in grupos.values():
        exigir(len(etiquetas[m]) == cantidad, (h, m, cantidad))
    for v, (m, B) in bloqueados.items():
        a = valor(v)
        for j in range(H):
            a = paso(a)
        for j in range(1, 8):
            a = paso(a)
            if hojas(a) - etiquetas[m]:
                exigir(j == 7 and B == 4, (v, j, B))
                cuenta["siete"] += 1
                print("siete", h, v, a, *sorted(hojas(a)-etiquetas[m]))
    cuenta["cerrados"] = len(bloqueados)
    sucesos = defaultdict(set)
    for v, m, *fila in enteros(nuevas/f"hojas{h}_5"):
        if minimos[m] < 0:
            continue
        for t, p, j in zip(fila[::3], fila[1::3], fila[2::3]):
            if p <= 0 or not L <= minimos[p] < 2*L or minimos[m] >= minimos[p]:
                continue
            w = minimos[p]
            exigir(t in etiquetas[p], (h, v, t))
            x = valor(v)
            camino, finales = calendario(x, H, j)
            z = 27*((fin(t)-27)//36)+20
            k = camino.index(z, 2)
            exigir(finales[-2]+2 < k <= finales[-1]+2, (v, k, j))
            a = camino[H+j]
            rutas = [r for s, r in bajar(a) if s == t]
            exigir(rutas and t in hojas(a), (v, a, t))
            if w == 8134871:
                print("entrada", h, w, valor(w), t, v, x, H+j, a, *rutas, camino.index(valor(w)), k, z)
            f = sucesos[w]
            f.add("entrada")
            if v == minimos[m]:
                f.add("minimo")
            if v < w:
                f.add("menor")
            if t in huella(valor(w), H):
                f.add("etiqueta")
            if t in hojas(valor(w)):
                f.add("inicial")
            if valor(w) in camino[:k+1]:
                f.add("origen")
                if camino.index(valor(w)) <= H+j:
                    f.add("en_plazo")
            cuenta["ternas"] += 1
    for f in sucesos.values():
        cuenta.update(f)
    return cuenta


def main():
    p = argparse.ArgumentParser()
    for nombre in ("base", "datos", "nuevas"):
        p.add_argument(nombre, type=Path)
    p.add_argument("inicio", type=int)
    p.add_argument("fin", type=int)
    a = p.parse_args()
    ejemplos()
    total = Counter()
    claves = ("0_1 0_2 1_1 1_2 1_3 cerrados siete ternas entrada minimo menor "
              "etiqueta inicial origen en_plazo").split()
    print("h", *claves)
    for h in range(a.inicio, a.fin+1):
        c = analizar(a.base, a.datos, a.nuevas, h)
        total.update(c)
        print(h, *(c[k] for k in claves), flush=True)
    print("total", *(total[k] for k in claves))


if __name__ == "__main__":
    main()
