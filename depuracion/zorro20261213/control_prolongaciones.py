"""Un lado por componente, con fechas individuales y terminales sin contraer."""
import argparse
import json
from collections import Counter, defaultdict
from itertools import zip_longest
from pathlib import Path

from control_persistencia import agregar
from control_regreso_total import exigir
from control_transicion import enteros, pares


def comparar(d, h, delta):
    familias = defaultdict(dict)
    lado = {}
    ubicacion = {}
    primero = {}
    trazas = defaultdict(list)
    for a, b in zip_longest(enteros(d/f"lados{h}_{delta}"), enteros(d/f"hojas{h}_{delta}")):
        exigir(a and b and a[:2] == b[:2], (h, a, b))
        v, m = a[:2]
        exigir(m > 0 and v not in lado and len(a) % 2 == 0 and len(b) % 3 == 2, (a, b))
        fechas = {}
        contacto = {}
        for s, p, i in zip(b[2::3], b[3::3], b[4::3]):
            exigir(s not in fechas and p != m and 1 <= i <= delta, b)
            fechas[s] = i
            destino = 2*p if p >= 0 else 2*s+1
            exigir(ubicacion.setdefault(s, destino) == destino, s)
            contacto[destino] = min(i, contacto.get(destino, i))
        exigir(contacto == dict(zip(a[2::2], a[3::2])), (a, b))
        traza = []
        for i in sorted(set(fechas.values())):
            hojas = frozenset(s for s, f in fechas.items() if f <= i)
            familias[m].setdefault(hojas, (v, i))
            traza.append(hojas)
        trazas[m].append(traza)
        lado[v] = m, set(contacto)
    for m, grupo in familias.items():
        orden = sorted(grupo, key=len)
        exigir(all(a < b for a, b in zip(orden, orden[1:])), (m, orden))
        exigir(all(t == orden[:len(t)] for t in trazas[m]), m)
        exigir(3*len(orden) <= delta+4, m)
        v, i = grupo[orden[-1]]
        exigir(lado[v] == (m, {ubicacion[s] for s in orden[-1]}), m)
        primero[m] = v
    return familias, lado, primero


def componentes(lado, entradas):
    raiz = {}

    def buscar(x):
        raiz.setdefault(x, x)
        while raiz[x] != x:
            raiz[x] = raiz[raiz[x]]
            x = raiz[x]
        return x

    for v in entradas:
        m, destinos = lado[v]
        for t in destinos:
            a, b = buscar(2*m), buscar(t)
            raiz[max(a, b)] = min(a, b)
    return {x: buscar(x) for x in raiz}


def distancia(origen, vecinos, minimos, umbral):
    vistos = {origen}
    capa = [origen]
    n = 0
    while capa:
        n += 1
        nueva = []
        for m in capa:
            for t in vecinos.get(m, ()):
                if t not in vistos:
                    if t in minimos and minimos[t] < umbral:
                        return n
                    vistos.add(t)
                    nueva.append(t)
        capa = nueva
    return 0


def medir(d, cortes, h, delta, fichero, salida, total, ejemplos):
    L, H = 2 << h, 6*h//5
    familia, lado, representante = comparar(d, h, delta)
    alturas = Counter(len(f) for f in familia.values())
    print("orden", h, len(lado), len(familia), *[alturas[i] for i in (1, 2, 3)], max(alturas),
          file=fichero)
    union = componentes(lado, lado)
    exigir(union == componentes(lado, representante.values()), h)
    finales = {s: (w, m) for s, w, m, *_ in enteros(cortes/f"plazo{h}")}
    nuevos = pares(cortes/f"p{h}.raices")
    minimos = {}
    grupos = defaultdict(list)
    valores = {}
    aperturas = set()
    for s, w, m, *_ in enteros(cortes/f"base{h}"):
        u, j = finales[nuevos[s]]
        grupos[j].append(m)
        valores[m] = u
        if w >= 0:
            minimos[2*m] = w
        if s != nuevos[s]:
            aperturas.add(m)
        exigir(union.get(2*m, 2*m) == 2*j, (m, j))
        exigir(m not in familia or m in aperturas, m)
    exigir(len(grupos) == len(finales), h)
    print("apertura", h, len(aperturas), len(aperturas-set(familia)), file=fichero)
    vecinos = defaultdict(set)
    emisores = defaultdict(set)
    contactos = {}
    for m, v in representante.items():
        grupo = lado[v][1] | {2*m}
        contactos[2*m] = grupo
        for x in grupo:
            emisores[x].add(2*m)
            vecinos[x].update(grupo-{x})
    cruces = defaultdict(Counter)
    local = Counter()
    for x, w in minimos.items():
        if w < L:
            continue
        m = x//2
        u = valores[m]
        grado = distancia(x, vecinos, minimos, w)
        franja = distancia(x, vecinos, minimos, L)
        exigir(0 <= u <= w and (grado > 0) == (u < w) and (franja > 0) == (u < L), (w, u))
        exigir(not franja or franja >= grado, (w, franja))
        baja = {t for t in vecinos[x] if t in minimos and minimos[t] < w}
        propio = bool(baja & contactos.get(x, set()))
        menor = bool(baja & emisores[x])
        tercero = any(y != x and (baja-{y}) & contactos[y] for y in emisores[x])
        mismo = w in lado and bool(baja & lado[w][1])
        exigir((propio or menor or tercero) == (grado == 1) and (not mismo or propio), w)
        exigir(not propio or m in aperturas, w)
        clase = "igual" if u == w else "misma" if u >= L else "inferior" if u else "base"
        local["lados", grado, clase] += 1
        if franja:
            local["franja", franja] += 1
        if grado == 1:
            local["origen", int(propio), int(menor), int(tercero), int(mismo)] += 1
        if grado and m not in aperturas:
            local["bloqueo", grado, int(menor), int(tercero)] += 1
        if grado > 1:
            ejemplos.setdefault(("combinado", grado), (h, w, m, u))
        if propio and not mismo:
            ejemplos.setdefault(("otro_lado", 1), (h, w, m, u, representante[m]))
        if tercero and not propio and not menor:
            ejemplos.setdefault(("tercero", 1), (h, w, m, u,
                min(representante[y//2] for y in emisores[x] if baja & contactos[y])))
        cruces["uno"][grado == 1, u < w] += 1
        cruces["franja"][franja == 1, u < L] += 1
        cruces["propio"][mismo, propio] += 1
        cruces["direcciones"][propio, menor] += 1
        cruces["tercero"][tercero, propio or menor] += 1
        cruces["apertura"][m in aperturas, m in familia] += 1
    for clave, cuentas in sorted(cruces.items()):
        agregar(salida, "prolongacion_"+clave, h, H, cuentas.elements())
    print("coste", h, *[sum(v for k, v in local.items() if k[:2] == ("lados", i))
                         for i in range(1, 6)], file=fichero)
    total.update(local)
    print(h, flush=True)


def calcular(datos, cortes, carpeta):
    carpeta.mkdir(parents=True, exist_ok=True)
    salida, total, ejemplos = [], Counter(), {}
    with (carpeta/"prolongaciones_20261216.txt").open("w", encoding="ascii") as fichero:
        for h in range(13, 22):
            medir(datos, cortes, h, 5, fichero, salida, total, ejemplos)
        for clave, cuenta in sorted(total.items()):
            print(*clave, cuenta, file=fichero)
        for clave, ejemplo in sorted(ejemplos.items()):
            print(*clave, *ejemplo, file=fichero)
    with (carpeta/"cruce_prolongaciones_20261216.jsonl").open("w", encoding="ascii") as f:
        for fila in sorted(salida, key=lambda a: (a["serie"], a["indice"])):
            print(json.dumps(fila, separators=(",", ":")), file=f)


if __name__ == "__main__":
    analizador = argparse.ArgumentParser()
    analizador.add_argument("datos", type=Path)
    analizador.add_argument("cortes", type=Path)
    analizador.add_argument("salida", type=Path)
    opciones = analizador.parse_args()
    calcular(opciones.datos, opciones.cortes, opciones.salida)
