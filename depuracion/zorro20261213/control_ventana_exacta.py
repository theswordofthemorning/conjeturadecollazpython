"""Calendario ordinario hasta H+5 y descomposición de los descensos."""
import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

from control_persistencia import agregar, elegido, fin, paso, valor
from control_regreso_total import exigir, factor
from control_transicion import enteros, pares


def limite(a):
    d = 0
    while a > 1:
        if a % 2 == 0:
            a //= 2
            d += 1
        elif a % 4 == 1:
            a = (3*a+1)//4
            d += 2
        elif fin(a) % 4 == 1:
            a //= 2
            d += 1
        else:
            d += factor(a+1, 2)[0]
            break
    return d


def etiqueta(n):
    r, u = factor(36*n+27, 3)
    return 2**r*u-1


def codigo(s):
    if s == 1:
        return 0
    l = s//3 if s % 3 == 0 else s//6
    v = 2*(l//9)+1 if l % 9 == 2 else 2*l
    exigir(elegido(v) and valor(v) == 9*l+2 and s in (3*l, 6*l+1), (s, v))
    return v


def calendario(x, H, delta):
    camino = [x]
    for _ in range(H+delta):
        camino.append(paso(camino[-1]))
    finales = [i+limite(camino[i]) for i in range(H, H+delta+1)]
    exigir(finales == sorted(finales), x)
    while len(camino) <= finales[-1]+2:
        camino.append(paso(camino[-1]))
    return camino, finales


def salidas(v, H, K):
    camino, finales = calendario(valor(v), H, 5)
    exigir(finales[0]+2 <= K, (v, K, finales))
    nuevas = {}
    bajas = {}
    primera = None
    i = K+1
    for d, f in enumerate(finales):
        while i <= f+2:
            if camino[i] % 27 == 20:
                n = camino[i]//27
                t = etiqueta(n)
                if primera is None:
                    primera = t
                nuevas.setdefault(t, d)
                bajas[t] = 2*(16*n+11)
            i += 1
        if camino[f] in (1, 5):
            nuevas.setdefault(1, d)
            if primera is None:
                primera = 1
        else:
            exigir(camino[f+2] % 27 == 20, (v, d))
    return nuevas, bajas, primera


def analizar(base, hojas, datos, h, registros, estratos):
    H, L = 6*h//5, 2 << h
    grupos = {s: (w, m, total) for s, w, m, total, *_ in enteros(base/f"base{h}")}
    por_menor = {m: w for w, m, total in grupos.values()}
    despues = {s: w for s, w, *_ in enteros(base/f"plazo{h}")}
    raiz = pares(base/f"p{h}.raices")
    incidencias = {}
    for v, m, *fila in enteros(hojas/f"hojas{h}_5"):
        incidencias[v] = m, {t: (p, i) for t, p, i in zip(fila[::3], fila[1::3], fila[2::3])}
    datos_minimo = {}
    salio = {}
    filas = defaultdict(Counter)
    cuenta = Counter()
    for v, s, K, ini, propia, completa, fisicas, _, _ in enteros(datos/f"extremos{h}"):
        w, m, total = grupos[s]
        nuevas, bajas, primera = salidas(v, H, K)
        anterior, contactos = incidencias.pop(v, (m, {}))
        exigir(anterior == m and nuevas == {t: i for t, (_, i) in contactos.items()}, (h, v, s))
        cuenta.update(lados=1, salen=int(bool(nuevas)), contactos=len(nuevas))
        if not L <= w < 2*L:
            continue
        f = filas[w]
        if v == w:
            tipo = 0 if total == 1 else 1 if completa == propia else 2
            datos_minimo[w] = tipo, propia-fisicas, completa-fisicas, despues[raiz[s]]
        if not nuevas:
            continue
        exigir(salio.setdefault(w, primera) == primera, (h, w))
        f["salida"] = 1
        f["primera_base"] = int(contactos[primera][0] == 0)
        for t, (p, fecha) in contactos.items():
            directo = codigo(t) < w
            menor = p >= 0 and 0 <= por_menor[p] < w
            exigir(not directo or menor, (v, t, p))
            exigir(t == 1 or bajas[t] >= 3*w or directo, (v, t))
            if menor:
                f["propia"] = 1
                if v == w:
                    f["solo"] = 1
                if t == primera:
                    f["primera_menor"] = 1
            if p == 0:
                f["enemisma"] = 1
            if directo:
                f["directo"] = 1
            if t == 1:
                f["uno"] = 1
            elif bajas[t] < 3*w:
                f["umbral"] = 1
    exigir(not incidencias and filas.keys() == datos_minimo.keys(), h)
    cruces = defaultdict(list)
    for w, (tipo, A, B, u) in datos_minimo.items():
        f = filas[w]
        exigir((tipo == 2) == (B > A) and A >= 1 and u <= w, (w, u))
        exigir(f["solo"] <= f["propia"] <= (u < w) and f["primera_base"] <= f["enemisma"] <= (u == 0), w)
        cuenta.update(f)
        cuenta.update(minimos=1, baja=int(u < w), inferior=int(u < L), base=int(u == 0))
        estratos[tipo, min(B, 6)].update(total=1, baja=int(u < w), base=int(u == 0),
                                          salen=f["salida"], primera=f["primera_base"])
        cruces["primera"].append((bool(f["primera_base"]), u == 0))
        cruces["contacto"].append((bool(f["primera_menor"]), bool(f["propia"])))
        cruces["elegido"].append((bool(f["directo"]), bool(f["propia"])))
        cruces["uno"].append((bool(f["uno"]), bool(f["enemisma"])))
        cruces["umbral"].append((bool(f["umbral"]), bool(f["directo"])))
        if tipo == 2:
            cruces["extra"].append((B >= 3, u < w))
    for nombre, votos in cruces.items():
        agregar(registros, "ventana_"+nombre, h, H, votos)
    return cuenta


def main():
    an = argparse.ArgumentParser()
    for p in ("base", "hojas", "datos", "cruce"):
        an.add_argument(p, type=Path)
    an.add_argument("inicio", type=int)
    an.add_argument("fin", type=int)
    args = an.parse_args()
    registros = []
    estratos = defaultdict(Counter)
    total = Counter()
    claves = ("lados salen contactos minimos baja inferior base salida propia solo primera_menor "
              "primera_base enemisma directo uno umbral").split()
    print("h", *claves)
    for h in range(args.inicio, args.fin+1):
        c = analizar(args.base, args.hojas, args.datos, h, registros, estratos)
        print(h, *(c[k] for k in claves), flush=True)
        total.update(c)
    print("total", *(total[k] for k in claves))
    print("tipo B total baja base salen primera_base")
    for k, c in sorted(estratos.items()):
        print(*k, *(c[j] for j in ("total", "baja", "base", "salen", "primera")))
    with args.cruce.open("w", encoding="ascii") as f:
        for registro in registros:
            print(json.dumps(registro, separators=(",", ":")), file=f)


if __name__ == "__main__":
    main()
