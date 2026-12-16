"""Antecedentes derechos, progresiones y enlaces reales en dos redes independientes."""
import argparse
import hashlib
import json
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

from control_regreso_total import entradas, exigir, factor, primero


def candidatas(j):
    e, v = factor(4*j+1, 3)
    q = (1 << e)*v
    casos = [(3, 21, 27, 7), (6, 21, 27, 17), (12, 24, 27, 2),
             (24, 24, 27, 1), (144, 36, 9, 7)]
    if e:
        casos.append((72, 36, 9, 5))
    posibles = {(a*q-b)//81: a for a, b, d, r in casos if q % d == r}
    fechas = {l//9: t for l, t in entradas(j) if l % 9 == 2}
    exigir(posibles.keys() == fechas.keys(), (j, posibles, fechas))
    exigir((len(fechas) == 2) == (q % 27 == 7) and len(fechas) <= 2, j)
    if len(fechas) == 2:
        k, n = sorted(fechas)
        exigir(n == 48*k+12 and q == 27*k+7, j)
    for n, t in fechas.items():
        exigir(primero(9*n+2) == (j, t), (n, j, t))
    return posibles


def clases(n):
    return (n % 8 == 3 or n % 16 == 7 or n % 32 == 8 or
            n % 64 in (24, 28) or n % 128 == 60)


def tabla():
    datos = {}
    for e in range(6):
        for c in range(2):
            d, a = 1 << (e+6+c), 3**(e+3)
            n = (d//4-8*3**e)*pow(a, -1, d) % d
            m = (a*n+8*3**e-d//4)//d
            datos[e, c] = (n, m, d, a)
    return datos


def admitidos(datos):
    razones = {i: Fraction(a, d) for i, (_, _, d, a) in datos.items()}
    piso = {i: Fraction(2*4**i[1], 9) for i in datos}
    tipos = {i for i in datos if razones[i]*piso[i] < 1}
    pares = set()
    for i, r in razones.items():
        for j, s in razones.items():
            if max(r*piso[i], piso[j], Fraction(4, 27)/s) < min(r, 1, 1/s):
                pares.add((i, j))
    peso = {i: 4096//d for i, (_, _, d, _) in datos.items()}
    exigir(sum(peso.values()) == 189, peso)
    exigir(len(tipos) == 11 and sum(peso[i] for i in tipos) == 188, tipos)
    exigir(len(pares) == 71 and sum(peso[i]*peso[j] for i, j in pares) == 20476, pares)
    return tipos, pares


def componer(palabra, datos):
    # (n,m) recorre (u+Dq,v+Aq), con A impar.
    u, v, d, a = 0, 0, 1, 1
    for i in palabra:
        b, g, f, k = datos[i]
        q = (b-v)*pow(a, -1, f) % f
        u, v = u+d*q, g+k*((v+a*q-b)//f)
        d, a = d*f, a*k
        exigir(0 <= u < d and v >= 0, (i, u, v, d))
    return u, v, d, a


def trayectoria(n, datos, residuos):
    i = residuos.get(n % 4096)
    if i is None:
        return None
    u, v, d, a = datos[i]
    return i, v+a*((n-u)//d)


def controlar(datos, residuos, tipos, pares):
    frecuencias = Counter(len(candidatas(j)) for j in range(32768))
    exigir(frecuencias == {0: 20023, 1: 10924, 2: 1821}, frecuencias)
    for e in range(7):
        valores = [j for j in range(27*3**e) if factor(4*j+1, 3)[0] == e]
        medidas = Counter(len(candidatas(j)) for j in valores)
        exigir(medidas == ({0: 9, 1: 8, 2: 1} if e else {0: 12, 1: 5, 2: 1}), (e, medidas))
    exigir(len(residuos) == 189, residuos)
    for n in range(65536):
        j, t = primero(9*n+2)
        exigir((j % 9 == 2) == clases(n), (n, j))
        z = trayectoria(n, datos, residuos)
        if j % 9 == 2:
            e, _ = factor(4*(j//9)+1, 3)
            c = t-e-6
            exigir((z is not None) == (e <= 5 and n % 16 == 8), (n, e, c))
            if z:
                exigir(z == ((e, c), j//9), (n, z, j, t))
        else:
            exigir(z is None, (n, z, j))
    print("Control inverso", sorted(frecuencias.items()), "directo", 65536, "periodos", 7)
    for i in sorted(datos):
        print("Arco", *i, *datos[i], "siguientes", [2*j[0]+j[1] for j in datos if (i, j) in pares])
    for palabra in [(i, j) for i in datos for j in datos]:
        u, v, d, a = componer(palabra, datos)
        for q in (0, 1, 17):
            n = u+d*q
            for e, c in palabra:
                j, t = primero(9*n+2)
                exigir(j % 9 == 2 and t == e+6+c and factor(4*(j//9)+1, 3)[0] == e, (n, j))
                n = j//9
            exigir(n == v+a*q, (palabra, n))
    palabra = []
    r = Fraction(1)
    for _ in range(128):
        i = (2 if r >= 1 else 3, 0)
        palabra.append(i)
        _, _, d, a = datos[i]
        r *= Fraction(a, d)
        exigir(Fraction(243, 256) <= r < Fraction(729, 512), r)
    u, v, d, a = componer(palabra, datos)
    n = u+d
    w = 4*n
    for i in palabra:
        exigir(n < w//2 and w <= 9*n+2, (i, n, w))
        j, t = primero(9*n+2)
        exigir(j % 9 == 2 and t == i[0]+6, (j, t, i))
        n = j//9
    exigir(n == v+a and n < w//2 and 2*w <= 27*n+6, n)
    print("Tipos", len(tipos), "pares", len(pares), "cadena aritmética", len(palabra),
          "bits de la entrada", (u+d).bit_length())


def elegido(v):
    k = v//2
    if v % 2:
        return k % 8 in (3, 5, 7)
    return not k or (k % 9 != 2 and k % 8 in (1, 5, 7))


def leer(ruta, h, extra):
    limite = 1 << (h+1)
    a = (ruta/f"a{h}_{extra}").read_bytes()
    b = (ruta/f"b{h}_{extra}").read_bytes()
    exigir(a and a == b, (h, extra))
    grupos = defaultdict(list)
    resumen = {}
    previo = -1
    for fila in a.splitlines():
        x, w, menor, cantidad = map(int, fila.split())
        exigir(previo < x < 2*limite and limite <= w < 2*limite, (h, fila))
        previo = x
        grupos[w].append(x)
        exigir(resumen.setdefault(w, (menor, cantidad)) == (menor, cantidad), fila)
    for w, lados in grupos.items():
        exigir(resumen[w] == (lados[0], len(lados)), (w, lados))
        exigir(next(x for x in lados if elegido(x)) == w, (w, lados))
    print("Red", h, extra, len(a.splitlines()), hashlib.sha256(a).hexdigest())
    return grupos


def votar(cruces, nombre, f, c):
    cruces[nombre].update(total=1, formula=int(f), copa=int(c), ambas=int(f and c))


def medir(ruta, h, extra, datos, residuos, tipos, pares, ejemplos):
    grupos = leer(ruta, h, extra)
    H = 6*h//5+extra
    limite = 1 << (h+1)
    cruces = defaultdict(Counter)
    origen, largos, arcos = Counter(), Counter(), Counter()
    perdidos = set()
    for w, lados in grupos.items():
        k = w//2
        apoyos = {x//2 for x in lados if x//2 < k}
        exigir(all(x >= w or (x % 2 and x//2 < k) for x in lados), (w, lados))
        exigir(not perdidos.intersection(apoyos), w)
        perdidos.update(apoyos)
        votar(cruces, "componente_apoyos", len(apoyos) >= 1, len(apoyos) >= 2)
        if not apoyos:
            continue
        internos, directos = {}, {}
        for m in sorted(apoyos):
            e, _ = factor(4*m+1, 3)
            exigir(e <= 5 and 2*w <= 27*m+6 and not elegido(2*m+1), (m, w))
            candidatas_m = candidatas(9*m+2)
            exigir(len(candidatas_m) <= 1, (m, w))
            n = next(iter(candidatas_m), None)
            votar(cruces, "apoyo_antecedente", n is not None, m == min(apoyos))
            if n is None:
                origen["sin"] += 1
            elif n < k:
                exigir(n in apoyos and n not in internos and n % 16 == 8, (n, m, w))
                c = {12: 0, 24: 1}[candidatas_m[n]]
                exigir((e, c) in tipos and (w <= 9*n+2 if c == 0 else 4*w <= 9*n), (w, n, m))
                exigir(trayectoria(n, datos, residuos) == ((e, c), m), (n, m))
                exigir(primero(9*n+2) == (9*m+2, e+6+c), (n, m))
                internos[n] = (m, (e, c))
                arcos[e, c] += 1
                origen["interno"] += 1
                votar(cruces, "arco_interno", c == 1, n < m)
            elif n == k and w % 2:
                origen["propio"] += 1
            elif n < limite:
                exigir(2*n+1 in lados, (n, w))
                origen["en_rango"] += 1
            else:
                origen["fuera"] += 1
            j, _ = primero(9*m+2)
            if j % 9 == 2 and j//9 < k:
                exigir(j//9 in apoyos, (j, m, w))
                directos[m] = j//9
        exigir(directos == {n: m for n, (m, i) in internos.items()}, (w, directos, internos))
        destinos = set(directos.values())
        exigir(len(destinos) == len(internos), w)
        vistos = set()
        for n in sorted(apoyos-destinos):
            cadena, palabra = [n], []
            while n in internos:
                exigir(n not in vistos, (w, n))
                vistos.add(n)
                n, i = internos[n]
                cadena.append(n)
                palabra.append(i)
            exigir(n not in vistos, (w, n))
            vistos.add(n)
            exigir(all(p in pares for p in zip(palabra, palabra[1:])), (w, palabra))
            largos[len(palabra)] += 1
            if len(palabra) >= 2:
                ejemplos.append(f"h={h} H={H} w={w} cadena={cadena} tipos={palabra}")
        exigir(vistos == apoyos, ("ciclo", w, vistos, apoyos))
        votar(cruces, "minimo_interno", min(apoyos) in destinos, min(apoyos) in internos)
        votar(cruces, "fragmentos_apoyo", len(apoyos-destinos) > 1, len(internos) > 0)
        for n in apoyos:
            votar(cruces, "cadena_apoyo", n in destinos, n in internos)
    exigir(sum(origen.values()) == len(perdidos) == sum((j+1)*r for j, r in largos.items()), h)
    print("Apoyos", h, H, len(perdidos), dict(sorted(origen.items())), "longitudes",
          sorted(largos.items()), "arcos", sorted(arcos.items()))
    for nombre, c in sorted(cruces.items()):
        yield dict(serie=nombre, fecha="2026-12-16", indice=h, plazo=H, **c)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("datos", type=Path)
    p.add_argument("salida", type=Path)
    a = p.parse_args()
    datos = tabla()
    tipos, pares = admitidos(datos)
    residuos = {n: i for i, (b, _, d, _) in datos.items() for n in range(b, 4096, d)}
    controlar(datos, residuos, tipos, pares)
    ejemplos, filas = [], []
    for h in range(13, 22):
        for extra in (0, 5):
            filas.extend(medir(a.datos, h, extra, datos, residuos, tipos, pares, ejemplos))
    a.salida.mkdir(parents=True, exist_ok=True)
    (a.salida/"cruce_derechas_20261216.jsonl").write_text(
        "".join(json.dumps(f, ensure_ascii=False, separators=(",", ":"))+"\n" for f in filas),
        encoding="utf8")
    (a.salida/"ejemplos_derechas_20261216.txt").write_text("\n".join(ejemplos)+"\n", encoding="utf8")
    print("Cruces", len(filas), "cadenas de al menos dos enlaces", len(ejemplos))


if __name__ == "__main__":
    main()
