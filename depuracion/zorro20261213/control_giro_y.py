"""Reemplazos en las componentes pendientes y cortes de los códigos elegidos."""
import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

from control_derechas import elegido, leer, tabla, votar
from control_regreso_total import exigir, factor, hojas, paso, prefijo, primero


def indice(x):
    return 9*(x//2)+2 if x % 2 else x//2


def reconocer(n):
    if n % 16 != 8:
        return None
    j, t = primero(9*n+2)
    r, v = factor(27*n+8, 2)
    a = r-4
    c = int((3**a*v) % 4 != 1)
    exigir((j % 9 == 2) == (a >= c) == (n % 32 == 8 or n % 64 == 24), (n, j))
    if c > a:
        return None
    e = a-c
    m = (3**e*v-1)//4
    s = (1 << (e+3))*v-1
    l = 9*n//8 if c else (9*n+2)//2
    exigir(j == 9*m+2 and t == e+6+c and factor(4*m+1, 3) == (e, v), (n, j, t, e, c))
    exigir(elegido(2*l) and s == (6*l+1 if c else 3*l), (n, s, l))
    exigir(primero(l) == (j, t-1-2*c), (l, j, t))
    exigir(hojas(81*n+20) == hojas(9*l+2) == {s}, (n, m, s))
    return e, c, m, l, s


def comprobar(n, giro, plazos):
    e, c, m, l, s = giro
    t = e+6+c
    for H in sorted(set(plazos)):
        origen = prefijo(9*n+2, H)
        exigir(origen <= prefijo(l, H), (n, l, H))
        if H < e+3:
            exigir(origen == {s}, (n, H))
        if H == e+3:
            exigir(origen == {s} | hojas(54*m+13), (n, H))
        if H >= e+3:
            exigir(origen & hojas(81*m+20), (n, m, H))
        if H >= t:
            exigir(origen == {s} | prefijo(9*m+2, H-t), (n, m, H))
            exigir(origen == prefijo(l, H-1-2*c), (n, l, H, c))


def bordes():
    evaluados = Counter()
    for n in range(8, 65536, 16):
        g = reconocer(n)
        if g:
            e, c = g[:2]
            comprobar(n, g, [0, e+2, e+3, e+4, e+5+c, e+6+c, e+13+c])
            evaluados[c] += 1
    for e in (0, 1, 5, 6, 12, 20, 40):
        for c in (0, 1):
            d = 1 << (e+6+c)
            a = 3**(e+3)
            n = (d//4-8*3**e)*pow(a, -1, d) % d
            g = reconocer(n)
            exigir(g and g[:2] == (e, c), (n, g))
            comprobar(n, g, range(e+10))
    print("Bordes", sorted(evaluados.items()), "14 tipos con E hasta 40", flush=True)


def plazos():
    # Búsqueda directa del primer encuentro en la segunda progresión.
    d = tabla()
    casos = []
    for (a, b), (p, n, u, v) in d.items():
        for (e, c), (n0, m0, r, s) in d.items():
            i = next(j for j in range(r) if (n+v*j) % r == n0)
            x, y = p+u*i, n+v*i
            z = m0+s*((y-n0)//r)
            exigir(primero(9*x+2) == (9*y+2, a+6+b), (x, y))
            exigir(primero(9*y+2) == (9*z+2, e+6+c), (y, z))
            casos.append((a+b+e+9, max(x, y, z), x, y, z))
    for t in range(9, 21):
        print("Umbral", t, *min(f[1:] for f in casos if f[0] >= t))
    for h in range(9, 18):
        maxima = max(t for t, cota, *_ in casos if cota < (2 << h))
        exigir((maxima <= 6*h//5) == (h >= 11), (h, maxima))
        print("Altura", h, maxima, 6*h//5)


def visitar(x, y, plazo):
    for i in range(plazo+1):
        if x == y:
            return True
        x = paso(x)
    return False


def llegada(s, limite):
    a = s
    for j in range(limite+1):
        if a == 1:
            return j
        a = paso(a)
    raise ArithmeticError((s, limite))


def particion(etiquetas, puentes, omitir=None):
    # Códigos de lado no negativos. El terminal s es el vértice -s.
    padres = {}

    def raiz(x):
        padres.setdefault(x, x)
        while x != padres[x]:
            padres[x] = padres[padres[x]]
            x = padres[x]
        return x

    def unir(a, b):
        padres[raiz(a)] = raiz(b)

    for v, conjunto in etiquetas.items():
        if v != omitir:
            for s in conjunto:
                unir(v, -s)
    for v, (s, t) in puentes.items():
        if v != omitir:
            unir(-s, -t)
    partes = defaultdict(set)
    for v in etiquetas:
        if v != omitir:
            partes[raiz(v)].add(v)
    return frozenset(frozenset(x) for x in partes.values())


def minimos(partes):
    return sorted(min(x for x in parte if elegido(x)) for parte in partes if any(map(elegido, parte)))


def directa(etiquetas, omitidos):
    # Sólo intersecciones entre conjuntos originales. No se usan los reemplazos.
    restantes = set(etiquetas)-omitidos
    grupos = []
    while restantes:
        pila = [restantes.pop()]
        grupo = set(pila)
        while pila:
            x = pila.pop()
            vecinos = {v for v in restantes if not etiquetas[v].isdisjoint(etiquetas[x])}
            pila.extend(vecinos)
            grupo.update(vecinos)
            restantes.difference_update(vecinos)
        grupos.append(frozenset(grupo))
    return frozenset(grupos)


def medir(ruta, h, extra, ejemplos):
    H, L = 6*h//5+extra, 1 << (h+1)
    grupos = leer(ruta, h, extra)
    resumen, filas = Counter(), defaultdict(Counter)
    for w, lados in grupos.items():
        giros = {}
        for v in lados:
            if v % 32 == 17:
                g = reconocer(v//2)
                if g:
                    giros[v] = g
        if not giros:
            continue
        resumen["componentes"] += 1
        resumen["lados"] += len(lados)
        originales = {x: prefijo(indice(x), H) for x in lados}
        completo = frozenset([frozenset(lados)])
        exigir(directa(originales, set()) == completo, (w, lados))
        reducidas = originales.copy()
        puentes, alternativos, retirados = {}, {}, set()
        for v, g in giros.items():
            e, c, m, l, s = g
            n = v//2
            comprobar(n, g, [H])
            resumen["giros"] += 1
            votar(filas, "giro_admision", l < L, m < L)
            votar(filas, "giro_exponente", e > 5, c == 1)
            votar(filas, "giro_minimo", n < w//2, m < w//2)
            if l < L:
                exigir(2*l in originales and originales[v] <= originales[2*l], (v, l))
                resumen["izquierda"] += 1
            elif H < e+3:
                resumen["precoz"] += 1
            elif m < L:
                exigir(2*m+1 in originales, (n, m))
                terminales = hojas(81*m+20)
                puentes[v] = s, min(terminales)
                alternativos[v] = s, max(terminales)
                resumen["enlaces"] += 1
            else:
                resumen["exterior"] += 1
                continue
            retirados.add(v)
            reducidas[v] = {s}
        exigir(particion(reducidas, puentes) == completo, (w, puentes))
        exigir(particion(reducidas, alternativos) == completo, (w, alternativos))
        sin_todos = minimos(particion(reducidas, {}))
        sin_originales = minimos(directa(originales, retirados))
        exigir(sin_todos == sin_originales and sin_todos[0] == w, (w, sin_todos, sin_originales))
        exigir(len(sin_todos) <= len(puentes)+1, (w, puentes))
        votar(filas, "giro_componente", bool(puentes), len(sin_todos) > 1)
        resumen["minimos_nuevos"] += len(sin_todos)-1
        intermedios = set()
        for v, (e, c, m, l, s) in giros.items():
            if v < w and m < w//2 and any(u < w and a[2] == v//2 for u, a in giros.items()):
                intermedios.add(v)
        if intermedios:
            resumen["intermedios"] += len(intermedios)
            exigir(all(any(u not in intermedios and u < w and a[2] == v//2
                           for u, a in giros.items()) for v in intermedios), (w, intermedios))
            exigir(len(directa(originales, intermedios)) == 1, (w, intermedios))
        for v, (s, t) in puentes.items():
            solas = particion(reducidas, puentes, v)
            real = directa(originales, {v})
            elegidas = minimos(solas)
            originales_sin_v = minimos(real)
            exigir(1 <= len(solas) <= 2 and 1 <= len(real) <= 2, (w, v, solas, real))
            exigir(particion(originales, {}, v) == real, (w, v))
            exigir(len(originales_sin_v) <= len(elegidas), (w, v, originales_sin_v, elegidas))
            privado = all(s not in originales[x] for x in lados if x != v)
            e, c, m, l, _ = giros[v]
            vecino = any(s in originales[x] and originales[x] & originales[2*m+1]
                         for x in lados if x != v)
            visita = any(visitar(9*indice(x)+2, 9*indice(v)+2, H-e-3)
                         for x in lados if x != v)
            destino = hojas(54*m+13)
            for terminal in destino:
                etiqueta = any(s in originales[x] and terminal in originales[x]
                               for x in lados if x != v)
                exigir(etiqueta == vecino, (v, s, terminal, vecino))
            pasos = llegada(s, 4096)
            resumen["maximo_llegada"] = max(resumen["maximo_llegada"], pasos)
            exigir((len(real) == 1) == (privado or vecino), (v, s, real))
            exigir(not visita or vecino, (v, s, t))
            resumen["privado"] += int(privado)
            resumen["vecino"] += int(vecino)
            resumen["visita"] += int(visita)
            resumen["separa_lados"] += len(real)-1
            votar(filas, "giro_visita", vecino, visita)
            votar(filas, "giro_lados", len(real) > 1, len(originales_sin_v) > 1)
            interno = v < w and m < w//2
            votar(filas, "giro_compartido", not privado, interno)
            votar(filas, "giro_corte", len(elegidas) > 1, len(originales_sin_v) > 1)
            resumen["corta_original"] += len(originales_sin_v)-1
            resumen["corta_reducida"] += len(elegidas)-1
            resumen["internos"] += int(interno)
            resumen["corta_interno"] += int(interno and len(originales_sin_v) > 1)
            if len(elegidas) > 1:
                if w in (1364695, 5997935):
                    for x in sorted(lados):
                        ejemplos.append(f"h={h} H={H} miembro={x} elegido={int(elegido(x))} "
                                        f"etiquetas={sorted(originales[x])}")
                ejemplos.append(f"h={h} H={H} w={w} n={v//2} m={m} E={e} c={c} l={l} "
                                f"s={s} destino={t} pasos_a_uno={pasos} visita={int(visita)} interna={int(interno)} comprimida={elegidas} "
                                f"original={originales_sin_v}")
    print("Cortes", h, H, dict(sorted(resumen.items())), flush=True)
    for serie, votos in sorted(filas.items()):
        yield dict(serie=serie, fecha="2026-12-16", indice=h, plazo=H, **votos)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("datos", type=Path)
    p.add_argument("salida", type=Path)
    a = p.parse_args()
    bordes()
    plazos()
    filas, ejemplos = [], []
    for h in range(13, 22):
        for extra in (0, 5):
            filas.extend(medir(a.datos, h, extra, ejemplos))
    a.salida.mkdir(parents=True, exist_ok=True)
    (a.salida/"cruce_giro_y_20261216.jsonl").write_text(
        "".join(json.dumps(f, ensure_ascii=False, separators=(",", ":"))+"\n" for f in filas),
        encoding="utf8")
    (a.salida/"ejemplos_giro_y_20261216.txt").write_text("\n".join(ejemplos)+"\n", encoding="utf8")
    print("Cruces", len(filas), "cortes entre elegidos en la red comprimida",
          sum(f["formula"] for f in filas if f["serie"] == "giro_corte"))


if __name__ == "__main__":
    main()
