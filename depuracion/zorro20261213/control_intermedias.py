"""Gatas y Ratón. Visitas puntuales de cuatro antes de la primera de uno."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
import json
from pathlib import Path
import re
import sqlite3

from control_bandas_fase3 import punto
from control_calendario_uno import armar, union
from control_coste import recuperar
from control_franjas import arista
from control_reinicios import paso
from control_reloj_cuatro import (MARCA, MAXIMO, MEDIO, avanzar, cruzar, fechas,
                                  firmas, retroceder, techo)
from control_rotacion_visita import inversas, SALIDA

AQUI = Path(__file__).resolve().parent
ALTO, CAMBIO, BAJO = F(27, 16), F(128, 81), F(51, 32)
ESTADOS = (MARCA, (1, 3, 10), (1, 9, 71), (1, 2, 20), (1, 2, 47), (0, 8, 76), (2, 4, 26))
M, A, B, V, W, C, R = range(7)
TOPES = (96, 104, 115, 123, 134, 142, 153, 161, 169, 180, 188, 199, 207, 218)
NIVELES = (29, 30, 37, 38, 40, 41, 48, 49, 56, 57)


def leer():
    texto = (AQUI/'RutasIntermedias.lean').read_text(encoding='utf-8')
    arcos, cierres = {}, defaultdict(list)
    for datos, palabra in re.findall(r'\(([\d,]+),"([01]+)"\)', texto):
        u, v, *limites = map(int, datos.split(','))
        if limites:
            a, b, c, d = limites
            cierres[u].append((F(a, b), F(c, d), palabra, v))
        else:
            arcos[u, v, len(palabra)] = palabra
    assert len(arcos) == 29 and len(cierres[M]) == len(cierres[V]) == 4
    return arcos, cierres


@lru_cache(None)
def ganancia(t):
    return max(F(3**p, 1 << j) for j, nivel in enumerate(inversas(t, 4)) for _, p in nivel)


def recorrer(u, p, l, h, dest=None, uno=None):
    estado = ESTADOS[u]
    w = F(3 if u in (B, R) else 1)
    for j, a in enumerate(map(int, p), 1):
        estado = avanzar(estado, a)
        z, c, t = estado
        w = w*3**a/2
        assert 0 <= z <= 4 and (c > 0 or j == len(p) and (z, c) == (1, 0))
        assert 1 <= l*w < h*w <= techo(z)
        if j == len(p) and dest in (M, V, W):
            assert t % 27 == 20 and MEDIO <= l*w < h*w <= ALTO
        elif j == uno:
            assert t % 3 == 2 and h*w <= MEDIO
        elif uno is None or j < uno:
            assert ganancia(t) <= l*w
    if dest is not None:
        assert estado == ESTADOS[dest]
        assert w == F(3**(5 if len(p) == 8 else 7), 1 << len(p))*(3 if dest in (B, R) else 1)
    else:
        assert (z, c) == (1, 0)


def comprobar_palabras(arcos, cierres):
    paso8, paso11 = F(3**5, 2**8), F(3**7, 2**11)
    assert CAMBIO*paso8 == MEDIO and CAMBIO*paso11 == ALTO
    assert [(d, a) for d in range(1, 12) for a in range(d+1)
            if F(8, 9) < F(3**a, 1 << d) < F(9, 8)] == [(8, 5), (11, 7)]
    for g in (8, 11):
        f = A if g == 8 else B
        necesarios = {(M, M), (f, M), (M, A), (M, B), (B, A), (B, B), (M, C), (B, C)}
        necesarios.update((u, v) for u in (V, W, R) for v in (V, R))
        if g == 8:
            necesarios.add((C, W))
        assert necesarios == {(u, v) for u, v, d in arcos if d == g}
    for (u, v, g), p in arcos.items():
        l, h = (CAMBIO, ALTO) if g == 8 else (MEDIO, CAMBIO)
        if u == W:
            h = min(h, BAJO)
        if v == W:
            assert BAJO*2**8/3**5 == F(136, 81)
            h = F(136, 81)
        recorrer(u, p, l, h, dest=v)
    for u in (M, V):
        bandas = union((l, h) for l, h, p, j in cierres[u])
        borde = F(32768, 19683)
        assert bandas == ([(MEDIO, borde), (borde, ALTO)] if u == M else [(MEDIO, ALTO)])
        for l, h, p, j in cierres[u]:
            recorrer(u, p, l, h, uno=j)
            if u == V:
                assert p[0] == '1' and avanzar(ESTADOS[V], 1) == avanzar(ESTADOS[W], 1)
                if l < BAJO:
                    recorrer(W, p, l, min(h, BAJO), uno=j)


def cerrar(bandas):
    # Para el descarte se permite además el punto de contacto entre abiertos.
    salida = []
    for l, h in sorted(bandas):
        if l >= h:
            continue
        if salida and salida[-1][1] >= l:
            salida[-1] = salida[-1][0], max(h, salida[-1][1])
        else:
            salida.append((l, h))
    return salida


def propagar(capa, previas):
    sig = defaultdict(list)
    for k, bandas in capa.items():
        for a in (0, 1):
            f = avanzar(k, a)
            if f not in previas:
                continue
            suelo = MEDIO if f[2] % 3 == 2 else F(1)
            for l, h in bandas:
                x, y = max(suelo, l*3**a/2), min(techo(f[0]), h*3**a/2)
                if x < y:
                    sig[f].append((x, y))
    return {k: cerrar(v) for k, v in sig.items()}


def visitas(capa):
    return {k: t for k, v in capa.items() if k[2] in (20, 47)
            and (t := cruzar(v, [(MEDIO, ALTO)]))}


def primera_rebaja(previas):
    # Admitir todas las visitas salvo las que llegan a V o W.
    especiales = {ESTADOS[V], ESTADOS[W]}
    capa = {MARCA: [(MEDIO, ALTO)]}
    for paso_fijo in range(1, 101):
        sig = propagar(capa, previas)
        nueva = capa.copy()
        for k, v in sig.items():
            if k in especiales:
                v = cruzar(v, [(ALTO, techo(k[0]))])
            if v:
                nueva[k] = cerrar(v+capa.get(k, []))
        if nueva == capa:
            break
        capa = nueva
    else:
        raise AssertionError('Falta el cierre de intervalos')
    primeras = {k: v for k, v in visitas(sig).items() if k in especiales}
    assert primeras == {ESTADOS[W]: [(MEDIO, BAJO)]}
    anteriores = visitas(capa)
    for g in range(1, 12):
        anteriores = propagar(anteriores, previas)
        if g in (8, 11):
            assert not especiales.intersection(visitas(anteriores))
    print('Cierre sin V ni W, iteraciones y ternas', paso_fijo, len(capa))


def descarte(previas, cierres):
    capa = {k: [(MEDIO if k[2] % 3 == 2 else F(1), techo(k[0]))] for k in previas}
    for _ in range(16):
        capa = propagar(capa, previas)
    entrada = visitas(capa)
    for k, sufijos in retroceder(previas, False):
        if k+4 > 57:
            break
        for f, v in entrada.items():
            posibles = cruzar(v, sufijos.get(f[:2], []))
            u = ESTADOS.index(f) if f in ESTADOS else None
            rutas = cierres[V if u == W else u] if u in (M, V, W) else []
            cubiertas = cerrar((l, min(h, BAJO) if u == W else h)
                              for l, h, p, j in rutas if len(p) <= k+4)
            assert posibles == cubiertas, (k+4, f, posibles, cubiertas)
    print('Ternas a la entrada y presupuestos entre 4 y 57', len(entrada), 54)


def candidatos(datos, h, b):
    return [i for i in range(h, b+1) if MEDIO < datos[i][1] < ALTO]


def cierre(cierres, s, especial):
    return min(((p, j) for l, h, p, j in cierres[V if especial else M] if l < s < h),
               key=lambda fila: len(fila[0]))


def activaciones(datos, reloj, mascara):
    # Máscara de las fechas interiores, de menor a mayor en los bits bajos.
    actual = (mascara << 1) | 1 | (1 << (len(reloj)-1))
    cambios = actual & ~(actual << 1)
    return [j for j in range(2, len(reloj))
            if cambios & (1 << j) and datos[reloj[j]][1] < BAJO]


def construir(datos, arcos, cierres, reloj, mascara, activar):
    h, b = reloj[0], reloj[-1]
    ph, s = datos[h]
    assert MEDIO < s < MAXIMO and mascara < 1 << max(0, len(reloj)-2)
    bits = (mascara << 1) | 1 | (1 << (len(reloj)-1))
    visitas = [i for j, i in enumerate(reloj) if bits & (1 << j)]
    cambios = activaciones(datos, reloj, mascara) if activar else []
    corte = cambios[0] if cambios else len(reloj)+1
    bloques = [armar(h, ph, (None, None, SALIDA, ''))]
    u = M
    for j in range(1, len(reloj)):
        if j == corte:
            v = W
        elif j > corte:
            v = V if bits & (1 << j) else R
        elif j == corte-1:
            v = C
        elif bits & (1 << j):
            v = M
        elif bits & (1 << (j+1)) and reloj[j+1]-reloj[j] == 8:
            v = A
        else:
            v = B
        g = reloj[j]-reloj[j-1]
        bloques.append(arcos[u, v, g])
        u = v
    q, paso_uno = cierre(cierres, datos[b][1], bool(cambios))
    p = ''.join(bloques)
    assert len(p) == b and p.count('1') == datos[b][0]
    return p+q, visitas, b+paso_uno


def orbita(p, elegidas, i):
    n = recuperar(p)+(1 << len(p))
    x, y, u, v = n, n+1, 0, 0
    reales = []
    for j, a in enumerate(map(int, p)):
        assert x != y and x % 2 == a and n <= x and 2*max(x, y) <= 17*n
        if j <= i:
            nivel = [x]
            for r in range(1, min(j, 4)+1):
                nivel = [2*w for w in nivel]+[(2*w-1)//3 for w in nivel if w % 3 == 2]
                menores = [w for w in nivel if w < n]
                if r == 1:
                    assert bool(menores) == (j == i)
                if menores and j < i:
                    assert r == 4 and len(menores) == 1 and 27*menores[0]+23 == 16*x
                    reales.append(j)
        u, v = u+x % 2, v+y % 2
        x, y = paso(x), paso(y)
    assert n <= x == y and 2*x <= 17*n and u == v and reales == elegidas
    return n


def comprobacion_fisica(datos, arcos, cierres):
    verificados = 0
    for h, b in [(85, 85), (85, 134), (85, 142), (85, 153), (85, 169),
                 (85, 218), (169, 237), (337, 2643), (4469, 4824)]:
        reloj = candidatos(datos, h, b)
        assert reloj[0] == h and reloj[-1] == b
        n = 1 << max(0, len(reloj)-2)
        casos = range(n) if n <= 256 else [0, 1, n//2, n//3, 2*n//3, n-2, n-1]
        for mascara in casos:
            for activar in (False, True):
                if activar and not activaciones(datos, reloj, mascara):
                    continue
                orbita(*construir(datos, arcos, cierres, reloj, mascara, activar))
                verificados += 1
    print('Órbitas enteras comprobadas', verificados)


def puntuar(datos, cierres, b):
    reloj = candidatos(datos, 85, b)
    s = datos[b][1]
    d0 = len(cierre(cierres, s, False)[0])
    d1 = len(cierre(cierres, s, True)[0])
    assert d1 <= d0
    return reloj, d0, d1


def contrastar_ramas(db, datos, puntos, vistos):
    # Una fila por prefijo terminal, con su multiplicidad de continuaciones por separado.
    for h in (126, 145, 164):
        registros = db.execute('''SELECT resto,uno,cuatro,cantidad FROM fase3ramas
                           WHERE indice=? AND cuatro<uno ORDER BY length(resto),resto''', (h,))
        muestra, firmas_vistas = [], Counter()
        for r, i, primero, cantidad in registros:
            assert primero == 85
            n = int(r)+(1 << h)
            x, y, p, q = n, n+1, 0, 0
            fechas_vistas = []
            marca = otra = h+1
            for k in range(i):
                if k >= 85 and x % 27 == 20 and 16*x < 27*n:
                    z = 1+p-q
                    c = y-3*x if not z else 3**(z-1)*y-x
                    f = z, c, x % 81
                    fechas_vistas.append(k)
                    if k > 85:
                        firmas_vistas[f] += 1
                        if f == MARCA:
                            marca = min(marca, k-85)
                        else:
                            otra = min(otra, k-85)
                assert k == 0 or x % 3 != 2 or 2*x > 3*n
                p, q = p+x % 2, q+y % 2
                x, y = paso(x), paso(y)
            assert x % 3 == 2 and 2*x < 3*n and fechas_vistas[0] == 85
            muestra.append((marca, otra, cantidad, len(fechas_vistas)))
            codigo = sum(1 << j for j, k in enumerate(candidatos(datos, 85, i)[1:])
                         if k in fechas_vistas)
            vistos[h] |= 1 << codigo
        xs = list(range(len(muestra)))
        print('Prefijos H, N, distribución por visitas', h, len(xs),
              sorted(Counter(t[3] for t in muestra).items()))
        print('Repeticiones por firma', sorted(firmas_vistas.items()))
        print('Clases con repetición y total',
              sum(c for m, o, c, j in muestra if j > 1), sum(t[2] for t in muestra))
        for t in (0, 11, 19, 30, 38, 49):
            cod = [int(m <= t)+2*int(o <= t) for m, o, _, _ in muestra]
            puntos.append(punto('abc_vueltas_cuatro', h, t, xs, cod))


def arbol(db, datos, h):
    # Propagar un conjunto de máscaras por nodo, conservando la altura y el resto
    # ternario. Los nodos del árbol histórico pueden compartir continuaciones.
    nodos = {k: (j, par, impar, uno, cuatro) for k, j, par, impar, uno, cuatro
             in db.execute('''SELECT nodo,nivel,par,impar,uno,cuatro FROM fase3arbol
                              WHERE indice=?''', (h,))}
    orden = {i: j for j, i in enumerate(candidatos(datos, 85, h)[1:])}
    capa = {(max(nodos), 4537745 % 81, 14): 1}
    vistos = 0
    for k in range(21, h):
        sig = defaultdict(int)
        for (nodo, t, p), codigos in capa.items():
            j, par, impar, uno, cuatro = nodos[nodo]
            assert k == j
            if uno:
                assert uno == k and 2*3**p < 3 << k and t % 3 == 2
                if cuatro == 85:
                    vistos |= codigos
                continue
            if k >= 85:
                a, b = ganancia(t).as_integer_ratio()
                hay = (a << k) > b*3**p
                if k == 85 and not hay:
                    continue
                if k > 85 and hay:
                    codigos <<= 1 << orden[k]
            for a, hijo in enumerate((par, impar)):
                if hijo:
                    sig[hijo, (3**a*t+a)*41 % 81, p+a] |= codigos
        capa = sig
        if not capa:
            break
    assert not capa
    return vistos


def patrones(datos, cierres, puntos, vistos):
    for b in TOPES:
        reloj, d0, d1 = puntuar(datos, cierres, b)
        m = len(reloj)-2
        xs = list(range(1 << m))
        act = [activaciones(datos, reloj, x) for x in xs]
        print('Última, libres, N, plazos, con cambio', b, m, len(xs), d0, d1, sum(map(bool, act)))
        for d in NIVELES:
            cod = [int(d >= d0)+2*int(d >= d1 and bool(v)) for v in act]
            puntos.append(punto('abc_patrones_cuatro', b, d, xs, cod))
        if d1 < d0 and m >= 2:
            for t in (0, 1, 2, 3, 4, 6, 8, 10, 12, 13):
                if t > m:
                    continue
                cod = [int(bool(v) and v[0] <= t+1)+2*int(bool(v) and v[-1] > m+1-t)
                       for v in act]
                puntos.append(punto('abc_memoria_cuatro', b, t, xs, cod))
        for h, soporte in vistos.items():
            if h <= b:
                continue
            # La máscara histórica incluye la última visita b como bit alto.
            patron = (soporte >> len(xs)) & ((1 << len(xs))-1)
            for x, v in zip(xs, act):
                plazo = d1 if v else d0
                presente = (patron >> x) & 1
                if presente:
                    assert plazo <= h-b, (b, h, x, plazo)
                if h-b == plazo or h-b == d0:
                    assert presente, (b, h, x, plazo)
    print('Máscaras distintas por H en la base', [(h, n.bit_count()) for h, n in vistos.items()])


def ejecutar(base):
    arcos, cierres = leer()
    comprobar_palabras(arcos, cierres)
    previas = firmas('Una')
    primera_rebaja(previas)
    descarte(previas, cierres)
    datos = {k: (p, s) for k, p, s in fechas(4824)}
    assert candidatos(datos, 85, 218)[1:] == list(TOPES)
    comprobacion_fisica(datos, arcos, cierres)
    puntos = []
    vistos = defaultdict(int)
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        contrastar_ramas(db, datos, puntos, vistos)
        for h in (172, 191, 210, 229, 248, 256):
            vistos[h] = arbol(db, datos, h)
    patrones(datos, cierres, puntos, vistos)
    print('Puntos y votos por serie')
    for serie in sorted({t['serie'] for t in puntos}):
        filas = [t for t in puntos if t['serie'] == serie]
        print(serie, len(filas), sum(t['total'] for t in filas))
    print('Puntos, votos', len(puntos), sum(t['total'] for t in puntos))
    return puntos


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--salida', type=Path)
    args = lector.parse_args()
    filas = ejecutar(args.base)
    if args.salida:
        args.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                               encoding='utf-8')
