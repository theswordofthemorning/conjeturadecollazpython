"""Cotejo independiente de las tres series de visitas intermedias."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import sqlite3

AQUI = Path(__file__).resolve().parent
TOPE = 218
FIN = TOPE+57


def T(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


@lru_cache(None)
def salto(z, c, t, a):
    # Representantes enteros con la paridad prescrita y el resto ternario.
    x = 8100+t+81*((a-t) % 2)
    y = 3*x+c if not z else (x+c)//3**(z-1)
    assert not z or 3**(z-1)*y == x+c
    u, v = T(x), T(y)
    j = z+x % 2-y % 2
    if not 0 <= j <= 4:
        return None
    d = v-3*u if not j else 3**(j-1)*v-u
    if 0 <= d <= 28:
        assert d or j == 1
        return j, d, u % 81


@lru_cache(None)
def ganancias(t):
    nivel = [(t+8100, 1)]
    cuatro = 16
    for j in range(1, 5):
        nivel = [(2*x, m) for x, m in nivel]+[
            ((2*x-1)//3, 3*m) for x, m in nivel if x % 3 == 2]
        if j == 1:
            uno = max(m for _, m in nivel)
        cuatro = max(cuatro, max(m for _, m in nivel) << (4-j))
    return uno, cuatro


@lru_cache(None)
def hijos(i, p, z, c, t):
    validos = []
    for a in (0, 1):
        siguiente = salto(z, c, t, a)
        if siguiente is None:
            continue
        j, d, u = siguiente
        s = 3**(p+a)
        if s <= 2 << i or 3**(p+a+int(j == 0)) >= 17 << i:
            continue
        g, f = ganancias(u)
        validos.append(((i+1, p+a, j, d, u), s < g << i, 8*s < f << i))
    return validos


@lru_cache(None)
def fusion(estado, falta):
    i, p, z, c, t = estado
    if (z, c) == (1, 0):
        return FIN+1 if falta else i
    if i >= FIN:
        return FIN+1
    return min((fusion(v, falta and not uno) for v, uno, cuatro in hijos(*estado)
                if not falta or uno or not cuatro), default=FIN+1)


def recorrer():
    # Desde la primera visita en 85. La posición de un bit identifica
    # una máscara completa hasta i. Su bit alto marca la última fecha.
    capa = {(85, 54, 0, 11, 47): 1}
    fechas = []
    p = 54
    for i in range(86, TOPE+1):
        if 3**p <= 1 << i:
            p += 1
        if 3 << i < 2*3**p and 16*3**p < 27 << i:
            fechas.append(i)
        sig = defaultdict(int)
        finales = defaultdict(int)
        for estado, codigos in capa.items():
            for v, uno, cuatro in hijos(*estado):
                if uno or v[2:4] == (1, 0):
                    continue
                if cuatro:
                    assert i == fechas[-1]
                    n = 1 << (len(fechas)-1)
                    finales[fusion(v, True)-i] |= codigos
                    sig[v] |= codigos << n
                else:
                    sig[v] |= codigos
        capa = sig
        if finales:
            minimo = [next(d for d in sorted(finales) if finales[d] >> x & 1)
                      for x in range(n)]
            assert max(minimo) <= 57
            print(i, sorted(Counter(minimo).items()))
            yield i, fechas.copy(), minimo


def filas(db, serie, indice, n):
    consulta = '''SELECT plazo,resto,formula,copa FROM fase3clases
                  WHERE serie=? AND indice=?'''
    cuentas = Counter()
    for t, r, f, c in db.execute(consulta, ('abc_'+serie, indice)):
        x = int(r)
        assert str(x) == r and 0 <= x < n
        cuentas[t] += 1
        yield t, x, f, c
    assert cuentas and set(cuentas.values()) == {n}


def verificar_patrones(db):
    votos = casos = 0
    for b, fechas, minimo in recorrer():
        m = len(fechas)-1
        casos += len(minimo)
        # Aquí se usa el 01 sólo para las columnas auxiliares. La unión
        # de las dos reglas se coteja con los mínimos obtenidos sin ellas.
        bajos = 0
        for j, i in enumerate(fechas[1:]):
            a = 1
            while a < 1 << i:
                a *= 3
            if 32*a < 51 << i:
                bajos |= 1 << j
        eventos = [~x & ((x | (1 << m)) >> 1) & bajos for x in range(1 << m)]
        for t, x, f, c in filas(db, 'patrones_cuatro', b, len(minimo)):
            assert bool(f or c) == (minimo[x] <= t)
            assert f == int(minimo[-1] <= t)
            assert c == int(bool(eventos[x]) and minimo[x] <= t)
            votos += 1
        if len(set(minimo)) > 1:
            for t, x, f, c in filas(db, 'memoria_cuatro', b, len(minimo)):
                assert f == int(bool(eventos[x] % (1 << t)))
                assert c == int(bool(eventos[x] >> (m-t)))
                votos += 1
    assert casos == 16383 and votos == 266738
    print('Patrones y votos contrastados', casos, votos)


def verificar_vueltas(db):
    votos = 0
    for h in (126, 145, 164):
        consulta = 'SELECT resto,uno FROM fase3ramas WHERE indice=? AND cuatro<uno'
        ramas = sorted((int(r), i) for r, i in db.execute(consulta, (h,)))
        opciones = []
        for r, i in ramas:
            # Otro levantamiento y prueba por ganancia en el árbol inverso.
            x = r+(3 << h)
            y = x+1
            p = q = 0
            repeticion = [h, h]
            for k in range(i):
                if k > 85:
                    uno, cuatro = ganancias(x % 81)
                    assert uno << k < 2*3**p
                    if cuatro << k > 16*3**p:
                        firma = q == p+1 and y == 3*x+11 and x % 81 == 47
                        repeticion[not firma] = min(repeticion[not firma], k-85)
                p, q = p+x % 2, q+y % 2
                x, y = T(x), T(y)
            opciones.append(repeticion)
        for t, x, f, c in filas(db, 'vueltas_cuatro', h, len(ramas)):
            u, v = opciones[x]
            assert (f, c) == (u <= t, v <= t)
            votos += 1
    assert votos == 226746
    print('Votos por prefijo contrastados', votos)


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    args = lector.parse_args()
    with sqlite3.connect(args.base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        verificar_patrones(db)
        verificar_vueltas(db)
