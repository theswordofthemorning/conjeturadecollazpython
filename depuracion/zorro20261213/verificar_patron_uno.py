"""Cotejo por entradas individuales, sin intervalos ni reglas de rotación."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import sqlite3

from verificar_intermedias import filas, ganancias, salto

AQUI = Path(__file__).resolve().parent
INICIO = (85, 54, 0, 11, 47)
INFINITO = 999


@lru_cache(maxsize=192)
def potencia(p):
    return 3**p


def hijos(estado):
    i, p, z, c, t = estado
    for a in (0, 1):
        sig = salto(z, c, t, a)
        if sig is None:
            continue
        j, d, u = sig
        s = potencia(p+a)
        if s <= 2 << i or s*(3 if j == 0 else 1) >= 17 << i:
            continue
        g, f = ganancias(u)
        yield (i+1, p+a, j, d, u), s < g << i, 8*s < f << i


@lru_cache(maxsize=40000)
def final(estado, limite):
    if estado[2:4] == (1, 0):
        return estado[0]
    if estado[0] == limite:
        return INFINITO+limite
    return min((final(v, limite) for v, _, _ in hijos(estado)), default=INFINITO+limite)


def referencia(i, p):
    # Plazo de referencia del calendario anterior.
    for d, a in ((4, 0), (22, 11), (25, 13), (28, 15), (31, 17), (33, 18),
                 (36, 20), (39, 22), (41, 23), (44, 25), (47, 27)):
        s = potencia(p+a)
        if (1 << (i+d-4)) < s and 16*s < 17 << (i+d-4):
            return d
    raise AssertionError(i)


def recorrer(tope):
    capa = {INICIO: 1}
    p = 54
    fechas = []
    for i in range(86, tope+1):
        if potencia(p) < 1 << i:
            p += 1
        s = potencia(p)
        candidato = 3 << i < 2*s and 16*s < 27 << i
        if candidato:
            fechas.append((i, 32*s < 51 << i))
        m = len(fechas)
        # Desde 207 se fijan a uno todas las decisiones salvo las seis más recientes.
        ancho = m if i <= 206 else 6
        sig, cierres = defaultdict(int), defaultdict(int)
        if 2*s < 3 << i:
            base = referencia(i, p)
            limite = i+(69 if i <= 206 or i == 439 else base)
        for estado, codigos in capa.items():
            if i == 207:
                codigos = sum(((codigos >> (((x+1) << (m-int(candidato)-6))-1)) & 1) << x for x in range(64))
            if candidato and i > 206:
                codigos = sum(((codigos >> (2*x+1)) & 1) << x for x in range(32))
            if not codigos:
                continue
            for v, uno, cuatro in hijos(estado):
                if uno:
                    assert 2*s < 3 << i
                    d = final(v, limite)-i
                    if i+d <= limite:
                        assert d >= base
                        cierres[d-base] |= codigos
                elif v[2:4] != (1, 0):
                    if cuatro:
                        assert candidato
                        sig[v] |= codigos << (1 << (ancho-1))
                    else:
                        sig[v] |= codigos
        capa = sig
        if 2*s < 3 << i:
            minimos = [next((d for d in sorted(cierres) if cierres[d] >> x & 1), INFINITO)
                       for x in range(1 << ancho)]
            yield i, base, fechas[-ancho:] if ancho else [], minimos


def comprobar(tabla, resultado, siguiente):
    from control_patron_uno import buscar, patron
    fechas, codigos, votos = 0, 0, 0
    for i, base, reloj, minimos in resultado:
        s = siguiente[i][1]
        v = buscar(tabla, s)
        nombres = [k for k, _ in reloj]
        for x, d in enumerate(minimos):
            t, activar = patron(nombres, siguiente, x)
            predicho = v[t+3*activar]
            if i <= 206 or i == 439:
                assert (INFINITO if predicho is None else predicho) == d, (i, x, predicho, d)
                codigos += 1
            assert (predicho == 0) == (d == 0)
            votos += 1
        fechas += 1
    print('Fechas, costes completos, decisiones en D', fechas, codigos, votos)


def reservas(reloj, minimos):
    m = min(len(reloj), 6)
    k = len(reloj)-m
    f = c = INFINITO
    for x in range(1 << m):
        if minimos[((x+1) << k)-1] != 0:
            continue
        libre = ((1 << m)-1) ^ x
        if not libre:
            f = 0
            continue
        t = m-((libre & -libre).bit_length()-1)
        cambio = any(bajo and j and (x >> (j-1)) % 4 == 2
                     for j, (_, bajo) in enumerate(reloj[-m:]))
        if cambio:
            c = min(c, t)
        else:
            f = min(f, t)
    return f, c


def verificar_base(db, resultado):
    votos = Counter()
    reservas_i = {}
    for i, base, reloj, minimos in resultado:
        if i >= 123:
            f, c = reservas(reloj, minimos)
            assert 1 <= min(f, c) <= 6
            reservas_i[i] = ((f, c), tuple(i-reloj[-j][0] if j <= 6 else INFINITO
                                           for j in (f, c)))
        if i > 206 and i != 439:
            continue
        for serie in ('patron_uno', 'seis_uno'):
            if not db.execute('SELECT 1 FROM fase3variaciones WHERE serie=? AND indice=?',
                              ('abc_'+serie, i)).fetchone():
                continue
            ancho = len(reloj) if serie == 'patron_uno' else 6
            for corte, x, f, c in filas(db, serie, i, 1 << ancho):
                codigo = ((x+1) << (len(reloj)-ancho))-1
                cambio = any(bajo and j and (codigo >> (j-1)) % 4 == 2
                             for j, (_, bajo) in enumerate(reloj))
                blancos = len(reloj)-codigo.bit_length()
                # Las omisiones terminales corresponden a los bits altos.
                simple = (1 << (len(reloj)-blancos))-1
                exito = minimos[codigo] <= corte
                assert bool(f or c) == exito
                assert (f, c) == (minimos[simple] <= corte, cambio and exito)
                votos[serie] += 1
    for j, serie in enumerate(('reserva_uno', 'anticipacion_uno')):
        for indice in (512, 1100, 4096, 8192):
            consulta = '''SELECT plazo,resto,formula,copa FROM fase3clases
                          WHERE serie=? AND indice=?'''
            for corte, r, f, c in db.execute(consulta, ('abc_'+serie, indice)):
                i = int(r)
                assert 123 <= i <= indice
                a, b = reservas_i[i][j]
                assert (f, c) == (a <= corte, b <= corte)
                votos[serie] += 1
    print('Votos comprobados', dict(votos))
    assert sum(votos.values()) == 209982


def construir(i, seleccion, d):
    from control_calendario_uno import armar
    from control_intermedias import orbita
    from control_rotacion_visita import SALIDA
    capa = {INICIO: armar(85, 54, (None, None, SALIDA, ''))}
    for j in range(86, i+d+1):
        sig = {}
        for estado, palabra in capa.items():
            for v, uno, cuatro in hijos(estado):
                if j <= i and (uno != (j == i) or j < i and cuatro != (j in seleccion)):
                    continue
                if (v[2:4] == (1, 0)) != (j == i+d):
                    continue
                sig.setdefault(v, palabra+str(v[1]-estado[1]))
        capa = sig
    palabra = next(iter(capa.values()))
    n = orbita(palabra, sorted(seleccion), i)
    print('i, H, número de visitas, n', i, i+d, len(seleccion), n)


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--solo-calculo', action='store_true')
    args = lector.parse_args()
    resultado = list(recorrer(8192))
    from control_patron_uno import candidatos, cortes, fechas
    siguiente = {i: (p, s) for i, p, s in fechas(8192)}
    comprobar(cortes(), resultado, siguiente)
    for i, base, reloj, minimo in resultado:
        if i in (122, 206, 439):
            print(i, 'mínimos', sorted(Counter(minimo).items()),
                  'primeros en D', [x for x, d in enumerate(minimo) if not d][:8])
    construir(122, {85}, 23)
    for i in (122, 206, 439):
        todas = set(candidatos(siguiente, 85, i))
        construir(i, todas, 69)
    construir(439, todas-{386, 421, 432}, 4)
    construir(439, todas-{421, 432}, 23)
    if not args.solo_calculo:
        with sqlite3.connect(args.base.resolve().as_uri()+'?mode=ro', uri=True) as db:
            verificar_base(db, resultado)
