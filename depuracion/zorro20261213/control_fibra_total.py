"""Escala por destino, red de regresos y recortes simultáneos de giros."""
import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

from control_derechas import elegido, leer, votar
from control_giro_y import indice, llegada, particion, reconocer, visitar
from control_regreso_total import entradas, exigir, factor, hojas, paso, prefijo, primero


def codigo(l):
    return 2*(l//9)+1 if l % 9 == 2 else 2*l


def ficha(l):
    a = 9*l+2
    p = 0
    while a % 4 == 0 and p < 2:
        a //= 4
        p += 1
    r, u = factor(a+1, 2)
    b = int(pow(3, r, 4)*u % 4 != 1)
    j, resto = divmod(3**(r+b)*u-9, 36)
    t = 2*p+r+2
    exigir(resto == 0 and primero(l) == (j, t), (l, j, t))
    contacto = 0 if r+b <= 2 else 2*p+r+b-2
    return j, t, p, r, b, contacto


def rango(datos, H):
    j, t, p, r, b, contacto = datos
    if H >= t:
        return H-t+2
    if H < contacto:
        return 0
    return 2 if b == 0 and r-max(0, H-2*p) <= 1 else 1


def nivel(j, k):
    if k == 0:
        exigir(j % 3 == 2, j)
        return hojas(16*(j//3)+11)
    s = hojas(8*j+1)
    return s if k == 1 else s | prefijo(j, k-2)


def ruta(a, meta):
    cola = [(a, "")]
    vistos = {a}
    for x, camino in cola:
        if x == meta:
            return camino
        if x < meta:
            continue
        hijos = []
        if x % 2 == 0:
            hijos.append((x//2, "P"))
        else:
            if x > 1 and x % 4 == 1:
                hijos.append(((3*x+1)//4, "D"))
            r, v = factor(x+1, 2)
            if x > 1 and pow(3, r, 4)*v % 4 == 1:
                hijos.append((x//2, "V"))
        if x % 3 == 2:
            hijos.append(((2*x-1)//3, "R"))
        for b, letra in hijos:
            if b >= meta and b not in vistos:
                vistos.add(b)
                cola.append((b, camino+letra))
    return None


def contactos(l, H, meta):
    x = 9*l+2
    for i in range(H+1):
        camino = ruta(x, meta)
        if camino is not None:
            yield len(camino), i, camino
        x = paso(x)


def bordes(destinos):
    conteo = Counter()
    for j in range(destinos):
        valores = {}
        for l, t in entradas(j):
            datos = ficha(l)
            exigir(datos[:2] == (j, t), (l, datos))
            conteo["origenes"] += 1
            if j % 3 == 2:
                primera = min(i for _, i, _ in contactos(l, t, 8*j+1))
                exigir(primera == datos[-1], (l, j, primera, datos))
                conteo["relojes"] += 1
            for H in range(t+4):
                k = rango(datos, H)
                real = prefijo(l, H)
                exigir(real == nivel(j, k) == valores.setdefault(k, real), (l, j, H, k))
                conteo["prefijos"] += 1
        previo = set()
        for k, conjunto in sorted(valores.items()):
            exigir(previo <= conjunto, (j, k))
            previo = conjunto
    print("Bordes", destinos, dict(conteo))
    for h, n in [(12, 2427), (29, 636291451), (34, 20361326440)]:
        l, H = 9*n+2, 6*h//5
        j, t, p, r, b, a = ficha(l)
        exigir(n < 2 << h and t > H and (a > H) == (h == 12), (n, t, a))
        exigir(elegido(2*n+1) == (h != 34), n)
        exigir(prefijo(l, H) == nivel(j, rango(ficha(l), H)), n)
        print("Umbral", h, n, H, j, t, p, r, b, a)
    caminos = list(contactos(9*14597+2, 15, 449441))
    exigir((7, 14, "DPPVPVP") in caminos and min(caminos)[0] > 1, caminos)
    print("Desvío", caminos)


def conectada(etiquetas, aristas):
    # Los terminales se representan por números negativos.
    vecinos = defaultdict(set)
    for x, etiquetas_x in etiquetas.items():
        for s in etiquetas_x:
            vecinos[x].add(-s)
            vecinos[-s].add(x)
    for x, y in aristas:
        vecinos[x].add(y)
        vecinos[y].add(x)
    cola = [next(iter(etiquetas))]
    vistos = set(cola)
    for x in cola:
        for y in vecinos[x]-vistos:
            vistos.add(y)
            cola.append(y)
    return etiquetas.keys() <= vistos


def recortes(h, H, w, originales, filas, cuenta, ejemplos):
    L = 2 << h
    testigos, visitas, marcas = {}, {}, {}
    for v in originales:
        if v % 32 != 17:
            continue
        giro = reconocer(v//2)
        if giro is None:
            continue
        e, c, m, l, s = giro
        if not l >= L > m or e+3 > H:
            continue
        cuenta["giros"] += 1
        llegada(s, 4096)
        marcas[v] = {s}
        derecha, izquierda, testigos[v] = set(), set(), set()
        pares = sorted(entradas(9*m+2))
        for x in originales.keys()-{v}:
            a = 9*indice(x)+2
            if visitar(a, 9*indice(v)+2, H-e-3):
                derecha.add(x)
            if visitar(a, 9*l+2, H-e-1):
                izquierda.add(x)
            rutas = list(contactos(indice(x), H, 72*m+17))
            for t in hojas(54*m+13):
                exigir(bool(rutas) == ({s, t} <= originales[x]), (h, H, v, x, t))
            if not rutas:
                continue
            testigos[v].add(x)
            largo, i, camino = min(rutas)
            exigir(camino in ("", "V"), (h, v, x, i, camino))
            for d in range(i+1):
                if a % 9 == 2:
                    ultimo, fecha = a//9, d
                a = paso(a)
            lugar = pares.index((ultimo, i-fecha+3+largo))
            cuenta["puesto_"+str(lugar)] += 1
            cuenta["via_"+(camino or "A")] += 1
            exigir(ultimo >= L and fecha > 0, (h, v, x, ultimo))
        visitas[v] = izquierda | derecha
        exigir(visitas[v] <= testigos[v] and bool(visitas[v]) == bool(testigos[v]), v)
        votar(filas, "fibra_visita", bool(derecha), bool(izquierda))
        if not derecha and izquierda:
            exigir(izquierda == testigos[v], (h, v, izquierda, testigos[v]))
            cuenta["solo_izquierda"] += 1
            cuenta["testigos_izquierda"] += len(izquierda)
            if cuenta["solo_izquierda"] == 1:
                ejemplos.append(f"h={h} H={H} w={w} n={v//2} m={m} l={l} E={e} "
                                f"visita_izquierda={sorted(izquierda)}")
    if not marcas:
        return
    candidatos = {v for v, xs in testigos.items() if xs}
    conflictos = {v for v in candidatos if not testigos[v]-candidatos}
    # Cada conflicto observado implica conservar uno de dos lados distintos.
    usados = set()
    for v in sorted(conflictos):
        par = testigos[v] | {v}
        exigir(len(par) == 2 and not usados & par, (w, v, par))
        usados.update(par)
        ejemplos.append(f"h={h} H={H} w={w} conflicto={v} unico={min(testigos[v])} "
                        f"miembros={sorted(originales)}")
    retirar = candidatos-conflictos
    for v in marcas:
        votar(filas, "fibra_recorte", v in candidatos, v in retirar)
    exigir(all(visitas[v]-retirar for v in retirar), (h, w, retirar))
    for borrar in (candidatos, retirar):
        reducidas = originales | {v: marcas[v] for v in borrar}
        partes = particion(reducidas, {})
        exigir((len(partes) > 1) == (borrar != retirar), (w, borrar, partes))
    cuenta["posibles"] += len(candidatos)
    cuenta["simultaneos"] += len(retirar)


def medir(ruta, h, extra, ejemplos):
    H, L = 6*h//5+extra, 2 << h
    grupos = leer(ruta, h, extra)
    cuenta, filas = Counter(), defaultdict(Counter)
    destinos, etiquetas = {}, {}
    for w, lados in grupos.items():
        originales, iniciales, siguiente, niveles = {}, {}, {}, {}
        familias = defaultdict(list)
        for v in lados:
            l = indice(v)
            datos = ficha(l)
            j, t, p, r, b, a = datos
            k = rango(datos, H)
            exigir(a <= H and k >= 1, (h, l, datos))
            iniciales[v] = hojas(9*l+2)
            originales[v] = prefijo(l, H)
            exigir(originales[v] == nivel(j, k), (h, l, j, k))
            for s in originales[v]:
                exigir(etiquetas.setdefault(s, w) == w, (w, v, s))
            exigir(destinos.setdefault(j, w) == w, (w, j))
            familias[j].append(v)
            niveles[v] = k
            y = codigo(j)
            votar(filas, "fibra_lado", y < 2*L, t <= H)
            if y < 2*L:
                exigir(y in lados and hojas(6*j+1) <= originales[v], (v, j))
                siguiente[v] = y
                exigir(y >= w or (y % 2 and not elegido(y)), (v, w, y))
            if v < w:
                votar(filas, "fibra_apoyo", y < 2*L, y < w)
            cuenta["lados"] += 1
        exigir(conectada(originales, []), w)
        simples = iniciales.copy()
        maximos = {v: {min(s)} for v, s in iniciales.items()}
        exteriores = 0
        for j, vs in familias.items():
            interior = codigo(j) < 2*L
            votos = {v: originales[v] for v in vs}
            u = max(vs, key=lambda x: niveles[x])
            exigir(all(s <= votos[u] for s in votos.values()), (w, vs))
            ganador = min((x for x in vs if votos[x] == votos[u]), key=indice)
            maximos[ganador] = votos[u]
            if not interior:
                simples[ganador] = votos[u]
                exteriores += 1
            votar(filas, "fibra_destino", len(vs) > 1, interior)
            votar(filas, "fibra_igual", len(set(map(indice, vs))) > 1,
                  any(s != votos[u] for s in votos.values()))
        exigir(conectada(maximos, []) and conectada(simples, siguiente.items()), (h, w))
        exigir(set().union(*originales.values()) == set().union(*simples.values()), w)
        cuenta["fibras"] += len(familias)
        cuenta["exteriores"] += exteriores
        cuenta["interiores"] += len(siguiente)
        cuenta["incidencias"] += sum(map(len, originales.values()))
        cuenta["reducidas"] += sum(map(len, simples.values()))+len(siguiente)
        cuenta["componentes"] += 1
        largos = []
        for v in lados:
            vistos = set()
            while v in siguiente:
                exigir(v not in vistos, (h, H, w, v))
                vistos.add(v)
                v = siguiente[v]
            largos.append(len(vistos))
        votar(filas, "fibra_salida", exteriores == 1, w in siguiente)
        votar(filas, "fibra_cadena", max(largos) >= 2, w in siguiente and siguiente[w] < w)
        if max(largos) > cuenta["longitud"]:
            cuenta["longitud"] = max(largos)
            v = lados[largos.index(max(largos))]
            camino = [v]
            while v in siguiente:
                v = siguiente[v]
                camino.append(v)
            ejemplos.append(f"h={h} H={H} w={w} camino={camino} "
                            f"salida={codigo(primero(indice(v))[0])}")
        recortes(h, H, w, originales, filas, cuenta, ejemplos)
    print("Reducción", h, H, dict(sorted(cuenta.items())), flush=True)
    for serie, votos in sorted(filas.items()):
        yield dict(serie=serie, fecha="2026-12-16", indice=h, plazo=H, **votos)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("datos", type=Path)
    p.add_argument("salida", type=Path)
    p.add_argument("--destinos", type=int, required=True)
    a = p.parse_args()
    bordes(a.destinos)
    filas, ejemplos = [], []
    for h in range(13, 22):
        for extra in (0, 5):
            filas.extend(medir(a.datos, h, extra, ejemplos))
    a.salida.mkdir(parents=True, exist_ok=True)
    (a.salida/"cruce_fibra_total_20261216.jsonl").write_text(
        "".join(json.dumps(f, ensure_ascii=False, separators=(",", ":"))+"\n" for f in filas),
        encoding="utf8")
    (a.salida/"ejemplos_fibra_total_20261216.txt").write_text(
        "\n".join(ejemplos)+"\n", encoding="utf8")
    print("Cruces", len(filas))


if __name__ == "__main__":
    main()
