"""Rehacer las distancias por incidencias y recuperar los caminos mínimos."""
import argparse
from collections import Counter, defaultdict, deque
from pathlib import Path

from control_regreso_total import exigir
from control_transicion import enteros


def buscar(m, limite, ofertas, lados, viejos):
    cola = deque([m])
    recorridos = {m: ()}
    usados = set()
    while cola:
        u = cola.popleft()
        for v in ofertas.get(u, ()):
            if v in usados:
                continue
            usados.add(v)
            for b in lados[v]:
                if b in recorridos:
                    continue
                recorrido = recorridos[u]+((v, b),)
                if b in viejos and viejos[b] < limite:
                    return recorrido
                recorridos[b] = recorrido
                cola.append(b)
    return ()


def medir(h, carpeta, cortes, f):
    L = 2 << h
    antiguos = {m: w for _, w, m, *_ in enteros(cortes/f"base{h}") if w >= 0}
    lado = {}
    emisor = {}
    for v, m, *pares in enteros(carpeta/f"lados{h}_5"):
        lado[v] = {m: 0}
        emisor[v] = m
        for t, i in zip(pares[::2], pares[1::2]):
            lado[v][t//2 if t % 2 == 0 else -(t//2)] = i
    referencia = {w: m for m, w in antiguos.items() if w >= L}
    for plazo in range(1, 6):
        ofertas = defaultdict(list)
        for v, fila in lado.items():
            for m, j in fila.items():
                if j <= plazo:
                    ofertas[m].append(v)
        con_tercero = 0
        solos = 0
        cuenta = Counter()
        for w, m in referencia.items():
            dos = tres = False
            for v in ofertas[m]:
                for b, i in lado[v].items():
                    if i <= plazo and b in antiguos and antiguos[b] < w:
                        if emisor[v] in (b, m):
                            dos = True
                        else:
                            tres = True
            con_tercero += int(tres)
            solos += int(tres and not dos)
            if tres and not dos:
                print("exclusivo", h, plazo, w, file=f)
            if plazo < 5:
                continue
            for c, umbral in enumerate((w, L)):
                traza = buscar(m, umbral, ofertas, lado, antiguos)
                exigir(c or (len(traza) == 1) == (dos or tres), (w, m))
                cuenta[c, len(traza)] += 1
                if len(traza) > 2 or w in (26967, 17275, 113399):
                    print("camino", h, w, m, umbral, len(traza),
                          *[(v, emisor[v], b, max(lado[v][u], lado[v][b]))
                            for u, (v, b) in zip([m]+[b for _, b in traza], traza)],
                          antiguos[traza[-1][1]] if traza else -1, file=f)
        print("terceros", h, plazo, con_tercero, solos, file=f)
    print("distancias", h, *sorted(cuenta.items()), file=f)
    return cuenta


def ejecutar(carpeta, cortes, salida):
    total = Counter()
    with salida.open("w", encoding="ascii") as f:
        for h in range(13, 22):
            total.update(medir(h, carpeta, cortes, f))
        print("total", *sorted(total.items()), file=f)


if __name__ == "__main__":
    analizador = argparse.ArgumentParser()
    analizador.add_argument("datos", type=Path)
    analizador.add_argument("cortes", type=Path)
    analizador.add_argument("salida", type=Path)
    opciones = analizador.parse_args()
    ejecutar(opciones.datos, opciones.cortes, opciones.salida)
