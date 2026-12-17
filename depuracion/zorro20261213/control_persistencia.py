"""Seguir cada mínimo sin volver a seleccionar la población tras mover el corte."""
import argparse
import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path

from control_derechas import elegido
from control_regreso_total import exigir, factor, paso, primero


def valor(v):
    return 81*(v//2)+20 if v % 2 else 9*(v//2)+2


def fin(a):
    r, u = factor(a+1, 2)
    return 3**r*u


def hoja(a):
    while a > 1:
        if a % 2 == 0:
            a //= 2
        elif a % 4 == 1:
            a = (3*a+1)//4
        elif a % 3 == 2:
            a = (2*a-1)//3
        elif fin(a) % 4 == 1:
            a //= 2
        else:
            break
    return a


def cadena(x):
    # Sólo se usa sobre la población finita. Un tope agotado aborta el control.
    s = hoja(x)
    for _ in range(1000):
        if s == 1:
            return
        n, r = divmod(fin(s)-27, 36)
        exigir(r == 0 and n >= 0 and hoja(16*n+11) == s, s)
        t = hoja(18*n+13)
        yield s, 24*n+17, t
        s = t
    raise ArithmeticError(x)


def leer(d, h, H):
    datos = (d/f'a{h}_{H}').read_bytes()
    exigir(datos == (d/f'b{h}_{H}').read_bytes(), (h, H))
    filas = {}
    grupos = defaultdict(list)
    L = 2 << h
    for linea in datos.splitlines():
        v, w, m, t = map(int, linea.split())
        exigir(0 < v < 2*L and v not in filas and w != 0, linea)
        filas[v] = w, m, t
        grupos[m].append(v)
    for m, lados in grupos.items():
        w = min((v for v in lados if elegido(v)), default=-1)
        exigir(m == min(lados) and all(filas[v] == (w, m, len(lados)) for v in lados), m)
    return {v: fila[0] for v, fila in filas.items()}, grupos


def inicial(d, h):
    datos, grupos = leer(d, h, 6*h//5)
    return {datos[m]: vs for m, vs in grupos.items() if datos[m] >= 2 << h}


def preparar(d, h):
    flechas = {}
    for w in inicial(d, h):
        for s, _, t in cadena(valor(w)):
            if s in flechas:
                exigir(flechas[s] == t, s)
                break
            flechas[s] = t
    with (d/f'fuentes{h}').open('w', encoding='ascii') as f:
        for s, t in sorted(flechas.items()):
            print(s, t, file=f)
    print(h, len(flechas), flush=True)


def lista(d):
    datos, grupos = leer(d, 21, 25)
    with (d/'cadenas').open('w', encoding='ascii') as f:
        for w in sorted(v for v in datos if v == datos[v]):
            print(w, *(c for _, c, _ in cadena(valor(w))), 0, file=f)
    with (d/'otras').open('w', encoding='ascii') as f:
        for m in sorted(grupos):
            if datos[m] < 0:
                print(m, *(c for _, c, _ in cadena(valor(m))), 0, file=f)


def agregar(salida, nombre, h, H, grupos):
    contar = Counter(grupos)
    total = sum(contar.values())
    exigir(total > 0, nombre)
    fila = dict(serie=nombre, fecha='2026-12-16', indice=h, plazo=H, total=total,
                formula=contar[True, False]+contar[True, True],
                copa=contar[False, True]+contar[True, True], ambas=contar[True, True])
    salida.append(fila)


def destino(v):
    j = primero((valor(v)-2)//9)[0]
    return 2*(j//9)+1 if j % 9 == 2 else 2*j


def trayectoria(x):
    for i in range(2000):
        if x == 1:
            return i
        x = paso(x)
    raise ArithmeticError(x)


def capas(d, h, origenes, salida, registro, pendientes):
    H = 6*h//5
    L = 2 << h
    p, grupos = leer(d, h, H)
    b, _ = leer(d, h, H+5)
    iniciales = {p[m]: vs for m, vs in grupos.items() if p[m] >= L}
    origenes[h] = iniciales
    # Cada componente de mínimo positivo se sigue incluso fuera de su franja.
    altos = {m: sum(v % 2 == 0 and 4*valor(v) > 9*L//16 for v in vs)
             for m, vs in grupos.items() if p[m] > 0}
    clave = max(altos, key=altos.get)
    print('masa', h, p[clave], altos[clave], len(grupos[clave]),
          max(len(grupos[m]) for m in altos), min(p[m] for m in altos), file=registro)
    if 18039 in p:
        vs = grupos[18039]
        exigir(p[18039] == 18039, h)
        print('ejemplo', h, len(vs), altos[18039], file=registro)
    for j, poblacion in origenes.items():
        conservan = [w for w in poblacion if p.get(w) == w]
        sin_base = [w for w in poblacion if w in p]
        for w in sin_base:
            exigir(0 < p[w] <= w, w)
        for w in poblacion:
            exigir(all(p.get(v, 0) == p.get(w, 0) for v in poblacion[w]), (h, w))
            if w not in p:
                pendientes.setdefault(w, h)
            else:
                exigir(w not in pendientes, w)
        print('seguimiento', j, h, len(poblacion), len(conservan),
              len(sin_base)-len(conservan), len(poblacion)-len(sin_base), file=registro)
        agregar(salida, 'persistencia_minimo', j, H, ((p.get(w) == w, w in p) for w in poblacion))
    faltas = [set(map(int, (d/f'faltan{h}_{t}').read_text().split())) for t in (H, H+5)]
    exigir(faltas[1] <= faltas[0], h)
    cruces = defaultdict(Counter)
    casos = Counter()
    if h < 21:
        K = 6*(h+1)//5
        reloj, _ = leer(d, h, K)
        ancho, _ = leer(d, h+1, H)
        ambos, _ = leer(d, h+1, K)
    for w, vs in iniciales.items():
        u = b.get(w, 0)
        exigir(0 <= u <= w and all(b.get(v, 0) == u for v in vs), w)
        casos['igual' if u == w else 'misma' if u >= L else 'menor' if u else 'base'] += 1
        marcas = [s for s, _, _ in cadena(valor(w))]
        m, n = (sum(s in faltan for s in marcas) for faltan in faltas)
        exigir(0 <= n <= m and m > 0 and (n == 0) == (u == 0), (w, m, n, u))
        exigir(trayectoria(valor(w)) > 0, w)
        distinto = {r for r in map(destino, vs) if r >= 2*L}
        exigir(distinto, w)
        cruces['persistencia_plazo'][u < w, u < L] += 1
        cruces['persistencia_base'][u < L, u == 0] += 1
        cruces['persistencia_marcas'][m == 1, u == 0] += 1
        cruces['persistencia_salida'][len(distinto) == 1, u == 0] += 1
        casos['una' if m == 1 else 'dos' if m == 2 else 'mas', u == 0] += 1
        if h < 21:
            a, r, t = ancho.get(w, 0), reloj.get(w, 0), ambos.get(w, 0)
            exigir(0 <= t <= min(a, r) and max(a, r) <= w and 0 <= u <= r, w)
            cruces['persistencia_ejes'][a < w, r < w] += 1
            cruces['persistencia_junta'][t < w, min(a, r) < w] += 1
            cruces['persistencia_admision'][min(distinto) < 4*L, t < w] += 1
            cruces['persistencia_doble'][m == 1, t < w] += 1
    print('plazo', h, *(casos[c] for c in ('igual', 'misma', 'menor', 'base')),
          *(casos[c, v] for c in ('una', 'dos', 'mas') for v in (False, True)), file=registro)
    for serie, grupos in sorted(cruces.items()):
        agregar(salida, serie, h, H, grupos.elements())
    return p


def final(d, origenes, p, pendientes, salida, registro):
    tabla = {}
    for linea in (d/'solucion').read_text().splitlines():
        w, g, c = map(int, linea.split())
        exigir(w not in tabla and 21 < g <= 48 and c % 24 == 17, linea)
        tabla[w] = g, c
    exigir(tabla.keys() == {w for w in p if p[w] == w}, len(tabla))
    datos, grupos = leer(d, 21, 25)
    restantes = [tuple(map(int, l.split())) for l in (d/'sin_elegido').read_text().splitlines()]
    exigir([m for m, _, _ in restantes] == sorted(m for m in grupos if datos[m] < 0), 'restantes')
    total = sum(len(grupos[m]) for m, _, _ in restantes)
    print('red', 2**23, 2**23-len(datos), len(grupos), len(tabla), len(restantes), total,
          max(g for m, g, c in restantes), file=registro)
    mayor = max(g for g, c in tabla.values())
    ultimos = [w for w in tabla if tabla[w][0] == mayor]
    exigir(len(ultimos) == 1 and max(g for _, g, _ in restantes) < mayor, ultimos)
    w = ultimos[0]
    print('extremo', w, mayor, *(v for v in datos if datos[v] == w), file=registro)
    for h, poblacion in origenes.items():
        techos = {}
        for w in poblacion:
            techos[w] = tabla[p[w]][0] if w in p else pendientes[w]
        exigir(min(techos.values()) > h, h)
        top = max(techos.values())
        mayores = [w for w in poblacion if techos[w] == top]
        print('ultimo', h, top, len(mayores), min(mayores), tabla[p[min(mayores)]][1], file=registro)
        for g in range(h+1, top+1):
            agregar(salida, 'persistencia_llegada', h, 6*g//5,
                    ((k == g, k <= g) for k in techos.values()))
        print('distribucion', h, *(f'{g}={n}' for g, n in sorted(Counter(techos.values()).items())),
              file=registro)
    exigir(len(pendientes)+sum(w in p for grupo in origenes.values() for w in grupo)
           == sum(map(len, origenes.values())), 'partición')


def medir(d, carpeta):
    salida = []
    origenes, pendientes = {}, {}
    carpeta.mkdir(parents=True, exist_ok=True)
    with (carpeta/'seguimiento_20261216.txt').open('w', encoding='utf-8') as registro:
        for h in range(13, 22):
            p = capas(d, h, origenes, salida, registro, pendientes)
        final(d, origenes, p, pendientes, salida, registro)
    with (carpeta/'cruce_persistencia_20261216.jsonl').open('w', encoding='utf-8') as archivo:
        for fila in sorted(salida, key=lambda x: (x['serie'], x['indice'], x['plazo'])):
            print(json.dumps(fila, ensure_ascii=False, separators=(',', ':')), file=archivo)
    for nombre in ('cadenas', 'solucion', 'otras', 'sin_elegido'):
        print(nombre, hashlib.sha256((d/nombre).read_bytes()).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tarea', choices=('preparar', 'medir'))
    parser.add_argument('datos', type=Path)
    parser.add_argument('salida', type=Path)
    args = parser.parse_args()
    if args.tarea == 'preparar':
        for h in range(13, 22):
            preparar(args.datos, h)
        lista(args.datos)
    else:
        medir(args.datos, args.salida)


if __name__ == '__main__':
    main()
