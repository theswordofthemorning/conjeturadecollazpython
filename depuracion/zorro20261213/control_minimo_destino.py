"""Comparar los mismos mínimos antes y después de admitir el destino completo."""
import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

from control_derechas import elegido, votar
from control_regreso_total import exigir
from control_transicion import enteros, pares


def componentes(grupos, contactos, limite):
    # Unión por incidencias. Para las hojas sin componente se usa el negativo del terminal.
    padre = {}
    def buscar(x):
        padre.setdefault(x, x)
        while padre[x] != x:
            padre[x] = padre[padre[x]]
            x = padre[x]
        return x

    for s, v, i, t, r, c in contactos:
        if i <= limite:
            a, b = buscar(s), buscar(r or -t)
            padre[max(a, b)] = min(a, b)
    menor = {}
    for s, w in grupos.items():
        if w >= 0:
            a = buscar(s)
            menor[a] = min(w, menor.get(a, w))
    return {s: menor.get(buscar(s), -1) for s in grupos}


def comparar(datos, carpeta, h, archivo, cruce):
    L, H = 2 << h, 6*h//5
    grupos = {s: w for s, w, *_ in enteros(datos/f"base{h}")}
    cortes = {s: w for s, w, *_ in enteros(datos/f"plazo{h}")}
    raices = pares(datos/f"p{h}.raices")
    lados = {v: s for v, s, _ in enteros(datos/f"grupos{h}")}
    consultas = {t: fila for t, *fila in enteros(carpeta/f"visita{h}")}
    contactos = list(enteros(carpeta/f"contactos{h}"))
    solicitudes = {w: s for s, w in grupos.items() if L <= w < 2*L}
    visitas = defaultdict(set)
    for w, v, i in enteros(carpeta/f"visitas{h}"):
        if w in solicitudes:
            exigir(grupos[lados[v]] <= v < w, (h, w, v))
            visitas[w].add(i)
    por_lado = defaultdict(list)
    for s, v, i, t, r, c in contactos:
        bruto, menor, j, k, ordinario, cero, *capas = consultas[t]
        exigir((bruto == -1) == (r == 0), (h, s, v, t, r, bruto))
        if r:
            exigir(lados.get(bruto, 1) == r, (h, t, r, bruto))
        if menor >= 0:
            exigir(elegido(menor) and lados.get(menor, 1) == r, (h, t, r, menor))
            exigir(0 <= grupos[r] <= menor, (h, t, r))
        exigir(cero == (c if c < 2*L else -1), (h, t, c, cero))
        por_lado[v].append((i, t, r, c))
    resultados = []
    for d in (4, 5):
        final = componentes(grupos, contactos, d)
        if d == 5:
            exigir(all(final[s] == cortes[raices[s]] for s in grupos), (h, "red"))
        votos = defaultdict(set)
        for v, propuestas in por_lado.items():
            s = lados[v]
            w = grupos[s]
            metas = {r for i, _, r, _ in propuestas if i <= d and r and grupos[r] >= 0}
            for r in metas:
                u = grupos[r]
                if 0 <= w < u:
                    votos[u].add("entra")
                elif any(grupos[t] < u for t in metas):
                    votos[u].add("tercero")
            if w not in solicitudes:
                continue
            for i, t, r, c in propuestas:
                if i > d:
                    continue
                bruto, m, j, k, ordinario, cero, uno, dos, tres = consultas[t]
                for campo, valor in (("codigo", c), ("uno", uno), ("dos", dos),
                                     ("tres", tres), ("ordinaria", ordinario),
                                     ("testigo", m), ("destino", grupos.get(r, -1))):
                    if 0 <= valor < w:
                        votos[w].add(campo)
                if r and 0 <= grupos[r] < w and v == w:
                    votos[w].add("solo")
        tabla = Counter()
        cruces = defaultdict(Counter)
        for w, s in sorted(solicitudes.items()):
            f = votos[w]
            if any(i <= d for i in visitas[w]):
                f.add("visita")
            if 0 <= final[s] < w:
                f.add("red")
            for a, b in zip(ORDEN, ORDEN[1:]):
                exigir(a not in f or b in f, (h, w, a, b))
            exigir("visita" not in f or "entra" in f, (h, w, f))
            exigir(not f or "red" in f, (h, w, f))
            if "red" in f and not f.intersection(("destino", "entra", "tercero")):
                f.add("cadena")
            if w % 2 == 0:
                continue
            tabla["total"] += 1
            tabla.update(f)
            previo = "codigo" in f or "visita" in f
            if not previo and "red" in f:
                tabla["resto"] += 1
                if "testigo" in f:
                    tabla["directa"] += 1
                elif "destino" in f:
                    tabla["interior"] += 1
                elif "entra" in f:
                    tabla["exterior"] += 1
                elif "tercero" in f:
                    tabla["otro"] += 1
            votar(cruces, "destino_codigo", "codigo" in f, "destino" in f)
            votar(cruces, "destino_visitante", "testigo" in f, "destino" in f)
            votar(cruces, "destino_sentido", "destino" in f, "entra" in f)
            print(h, w, s, d, final[s], *(int(c in f) for c in COLUMNAS), file=archivo)
        if d == 5:
            ruta = Path(__file__).with_name("ventana_exacta_20261216.txt")
            lineas = ruta.read_text().splitlines()
            previo = dict(zip(lineas[0].split(), map(int, lineas[h-12].split()), strict=True))
            for a, b in (("codigo", "directo"), ("destino", "propia"), ("solo", "solo"), ("red", "baja")):
                exigir(sum(a in votos[w] for w in solicitudes) == previo[b], (h, a, b))
        exigir(tabla["resto"] == sum(tabla[c] for c in ("directa","interior","exterior","otro","cadena")), h)
        for nombre, cuenta in cruces.items():
            fila = dict(serie=nombre, fecha="2026-12-17", indice=h, plazo=H+d, **cuenta)
            print(json.dumps(fila, separators=(",", ":")), file=cruce)
        resultados.append(tabla)
    return resultados


ORDEN = "codigo uno dos tres testigo destino red".split()
COLUMNAS = ORDEN + "ordinaria solo visita entra tercero cadena".split()
CAMPOS = ["total", *COLUMNAS, "resto", "directa", "interior", "exterior", "otro"]


def principal():
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--datos", type=Path, required=True)
    opciones.add_argument("--salida", type=Path, required=True)
    opciones.add_argument("--alturas", nargs="+", type=int, choices=range(13, 22), required=True)
    args = opciones.parse_args()
    totales = defaultdict(Counter)
    print("h d", *CAMPOS)
    with ((args.salida/"minimos.txt").open("w") as archivo,
          (args.salida/"cruce_minimo_destino_20261217.jsonl").open("w") as cruce):
        print("h w s d final", *COLUMNAS, file=archivo)
        for h in sorted(set(args.alturas)):
            for d, tabla in enumerate(comparar(args.datos, args.salida, h, archivo, cruce), 4):
                print(h, d, *(tabla[c] for c in CAMPOS), flush=True)
                totales["13-18" if h < 19 else "19-21", d].update(tabla)
                totales["total", d].update(tabla)
    for (grupo, d), tabla in sorted(totales.items()):
        print(grupo, d, *(tabla[c] for c in CAMPOS))


if __name__ == "__main__":
    principal()
