"""Dos distancias en cada ampliación. El algoritmo no sigue una cola infinita."""
import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

from consultar_transicion import sucesor
from control_persistencia import agregar
from control_regreso_total import exigir


def enteros(ruta):
    with ruta.open(encoding="ascii") as archivo:
        for linea in archivo:
            yield tuple(map(int, linea.split()))


def pares(ruta):
    resultado = {}
    for a, b in enteros(ruta):
        exigir(a not in resultado, a)
        resultado[a] = b
    return resultado


def inventario(d, nombre):
    filas = {}
    for s, *fila in enteros(d/nombre):
        exigir(s not in filas, s)
        filas[s] = fila
    mapa = {fila[1]: s for s, fila in filas.items()}
    nuevos = {}
    for m, w, total, izq, mitad, ex, ey in enteros(d/("cruce"+nombre)):
        s = mapa[m]
        f = filas[s]
        exigir((f[0], f[2], f[4]) == (w, total, izq) and s not in nuevos, s)
        nuevos[s] = mitad, ex, ey
    exigir(len(filas) == len(mapa) == len(nuevos) and filas[1][0] == 0, nombre)
    return filas, nuevos


def comprobar(d, h, datos):
    respuestas = pares(d/f"respuestas{h}")
    por_minimo = {fila[1]: s for s, fila in datos.items()}

    def buscar(t):
        m = respuestas[t]
        return t if m == -1 else por_minimo[m]

    for s, fila in datos.items():
        a, b = fila[-2:]
        exigir(respuestas[s] == fila[1] and buscar(sucesor(s)) == a, s)
        exigir(buscar(a) == a and buscar(sucesor(a)) == b, (s, a))


def traza(s, flechas):
    lista = [s]
    usados = {s}
    while s in flechas:
        s = flechas[s]
        exigir(s not in usados, s)
        usados.add(s)
        lista.append(s)
    return lista


def barrido(s, w, vecinos, minimos):
    # Control sin orientación, sobre la unión de los caminos relevantes.
    vistos = {s}
    capa = [s]
    coste = 0
    while capa:
        coste += 1
        nueva = []
        for u in capa:
            for t in vecinos[u]:
                if t not in vistos:
                    if t in minimos and minimos[t] < w:
                        return coste
                    nueva.append(t)
                    vistos.add(t)
        capa = nueva
    return 0


def tipo(u, w, L):
    if u == w:
        return "igual"
    if u >= L:
        return "misma"
    return "inferior" if u else "base"


def cambio(d, h, datos, eje, destino, registro, salida, totales, ejemplos):
    L = 2 << h
    nombre = eje+str(h)
    flechas = pares(d/nombre)
    raices = pares(d/(nombre+".raices"))
    exigir(datos.keys() == raices.keys(), nombre)
    vecinos = defaultdict(set)
    minimos = {}
    caminos = {}
    for s, fila in datos.items():
        paso = traza(s, flechas)
        exigir(paso[-1] == raices[s] and paso[-1] in destino, s)
        if s in flechas:
            exigir(flechas[s] == fila[-2], s)
        w = fila[0]
        if w >= 0:
            caminos[w] = paso
            minimos[s] = w
            for t, r in zip(paso, paso[1:]):
                vecinos[t].add(r)
                vecinos[r].add(t)
    exigir(len(minimos) == len(caminos), nombre)
    del flechas
    mejor = {}
    anterior = {}
    conteos = Counter()
    cruces = defaultdict(Counter)
    for w, paso in sorted(caminos.items()):
        s = paso[0]
        u = destino[paso[-1]][0]
        exigir(0 <= u <= w, (w, u))
        # Cada fuente anterior es estrictamente menor. La primera intersección
        # de sus caminos minimiza la suma de las dos longitudes.
        coste = min((i+mejor[t] for i, t in enumerate(paso) if t in mejor), default=0)
        franja = min((i+anterior[t] for i, t in enumerate(paso) if t in anterior), default=0)
        exigir((coste > 0) == (u < w), (s, coste, u, w))
        for i, t in enumerate(paso):
            mejor[t] = min(i, mejor.get(t, i))
        if w < L:
            for i, t in enumerate(paso):
                anterior[t] = min(i, anterior.get(t, i))
            continue
        exigir((franja > 0) == (u < L) and (not franja or coste <= franja), (w, franja))
        exigir(franja == barrido(s, L, vecinos, minimos), (s, franja))
        exigir(coste == barrido(s, w, vecinos, minimos), (s, coste))
        a, b = datos[s][-2:]
        prefijo = 1 if a == 1 else 2 if b == 1 else 3
        abierto = len(paso) > 1
        sale = abierto and a in minimos and minimos[a] < w
        entra = any(t in minimos and minimos[t] < w and caminos[minimos[t]][1:2] == [s]
                    for t in vecinos[s])
        exigir((coste == 1) == (sale or entra), (s, w))
        grupo = tipo(u, w, L)
        if franja:
            conteos["franja", franja, grupo] += 1
        conteos[grupo, coste] += 1
        conteos["prefijo", prefijo, grupo] += 1
        conteos["estado", abierto, grupo] += 1
        if coste == 1:
            conteos["uno", sale, entra, grupo] += 1
        if coste and not abierto:
            llave = (eje, "entrada")
            otro = next(v for v in sorted(vecinos[s]) if v in minimos and minimos[v] < w) if entra else 0
            if otro:
                ejemplos.setdefault(llave, (h, w, s, u, otro, minimos[otro]))
        cruces["franja"][franja == 1, u < L] += 1
        cruces["coste"][coste == 1, u < w] += 1
        cruces["apertura"][abierto, u < w] += 1
        cruces["entrada"][entra, sale] += 1
        cruces["cerca"][prefijo <= 2, u == 0] += 1
    for clave, c in sorted(cruces.items()):
        agregar(salida, "transicion_"+eje+"_"+clave, h, 6*h//5, c.elements())
    for grupo in ("igual", "misma", "inferior", "base"):
        distancias = sorted((k[1], v) for k, v in conteos.items() if k[0] == grupo)
        print(nombre, grupo, *(f"{k}={v}" for k, v in distancias), file=registro)
    totales[eje].update(conteos)


def medir(d, carpeta):
    salida, totales, ejemplos = [], defaultdict(Counter), {}
    carpeta.mkdir(parents=True, exist_ok=True)
    with (carpeta/"distancias_20261216.txt").open("w", encoding="ascii") as registro:
        for h in range(13, 22):
            datos, nuevos = inventario(d, f"base{h}")
            comprobar(d, h, datos)
            criterios = [s for s, fila in datos.items() if fila[0] > 0]
            for i in range(3):
                s = max(criterios, key=lambda s: (nuevos[s][i], -datos[s][0]))
                print("masa", h, i, nuevos[s][i], datos[s][0], sum(nuevos[t][i] for t in criterios),
                      file=registro)
            cambio(d, h, datos, "p", inventario(d, f"plazo{h}")[0], registro, salida, totales, ejemplos)
            if h < 21:
                cambio(d, h, datos, "a", inventario(d, f"base{h+1}")[0], registro, salida, totales, ejemplos)
            print(h, flush=True)
        for eje, cuentas in sorted(totales.items()):
            for k, v in sorted(cuentas.items()):
                print(eje, *k, v, file=registro)
        for k, fila in sorted(ejemplos.items()):
            print(*k, *fila, file=registro)
    with (carpeta/"cruce_transicion_20261216.jsonl").open("w", encoding="ascii") as archivo:
        for fila in sorted(salida, key=lambda a: (a["serie"], a["indice"])):
            print(json.dumps(fila, separators=(",", ":")), file=archivo)


if __name__ == "__main__":
    analizador = argparse.ArgumentParser()
    analizador.add_argument("datos", type=Path)
    analizador.add_argument("salida", type=Path)
    opciones = analizador.parse_args()
    medir(opciones.datos, opciones.salida)
