"""Dos colocaciones de las mismas piezas antes de la primera fusión."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

from capturar_20261213 import fila
from control_reinicios import CORTO, LARGO, FINAL, componer, paso

A = LARGO
B = (3809329748639739, 52, 35, 42318738095132995, -1)
ENTRADA = (5082385058103291, 53, 37, 254076337214392345, -1)
FUSION = (3181708348915449851, 63, 45, 1019124173478007183607, 0)
LIMITE = 1 << 17


def perfil(r, h):
    x, y = r, r+1
    p = q = 0
    bajos = [None, None]
    cima = 0
    retorno = baja = None
    for i in range(1, h+1):
        assert x != y and x % 2 + y % 2 > 0
        p += x % 2
        q += y % 2
        x, y = paso(x), paso(y)
        if x < r and baja is None:
            baja = i
        if p == q and abs(x-y) == 1 and retorno is None:
            retorno = i
        for lado, peso in enumerate((p, q)):
            valor = Fraction(3**peso, 1 << i)
            if bajos[lado] is None or valor < bajos[lado]:
                bajos[lado] = valor
            cima = max(valor, cima)
    return (*bajos, cima, Fraction(3**p, 1 << h)), (p, q, x, y, retorno, baja)


def piezas():
    fichas = {}
    print('L mínimo izquierdo, derecho, máximo conjunto, fin, primera bajada izquierda')
    for pieza, fecha in [(CORTO, 2), (A, 40), (B, None), (ENTRADA, None),
                          (FINAL, 39), (FUSION, None)]:
        r, h, s, a, signo = pieza
        for t in (0, 1, 57):
            ficha, (p, q, x, y, vuelta, baja) = perfil(r+(t << h), h)
            assert (p, q, y-x, min(x, y)) == (s, s, signo, a+3**s*t)
            assert vuelta == (h if signo else None)
            assert baja == (None if not t and pieza == CORTO else fecha)
        fichas[pieza] = ficha
        print(h, *ficha, baja)
    assert fichas[A][1] == fichas[B][1] == Fraction(1, 4)
    assert min(fichas[A][2], fichas[B][2]) > 3100
    assert 4*11*3100 > LIMITE
    assert max(fichas[A][2], fichas[B][2], fichas[FINAL][2])*16 < LIMITE
    for h, doble, prob in [(51, 145, 49), (52, 137, 51)]:
        # Cota inferior del coste de una letra y mayorante del número de hojas.
        assert Fraction(3**35, 1 << h)**4 > Fraction(4, 3)**(doble-2*h)
        assert 2**doble*(prob*256)**140 > (100*257)**140
    return fichas


def repartir(palabra):
    pendiente = Fraction(1)
    lista = []
    for pieza in [ENTRADA, *palabra]:
        lista.append(pieza)
        pendiente *= Fraction(3**pieza[2], 1 << pieza[1])
        g = 0
        while pendiente >= 16:
            pendiente *= Fraction(3, 4)
            lista.append(CORTO)
            g += 1
        assert 12 <= pendiente < 16
        assert g in {ENTRADA: (4,), A: (10, 11), B: (8, 9)}[pieza]
    return lista+[FINAL]


def por_piezas(lista, fichas):
    nivel, lado = Fraction(1), 0
    menores, mayores = [], []
    for pieza in lista:
        ficha = fichas[pieza]
        menores.append(nivel*ficha[lado])
        mayores.append(nivel*ficha[2])
        nivel *= ficha[3]
        if pieza[4] == -1:
            lado = 1-lado
    return min(menores), max(mayores), nivel


def punto(lista, fichas, datos):
    x, h, p = componer(lista)
    (f, _, c, a), final = perfil(x, h)
    assert (f, c, a) == por_piezas(lista, fichas)
    assert final[4] == 53 and x not in datos
    datos[x] = f >= 1, c <= LIMITE
    return h, p


def tablero(hasta):
    fichas = piezas()
    print('letras h peso serie total F C ambas')
    for k in range(1, hasta+1):
        distribuida, agrupada = {}, {}
        fechas = set()
        for palabra in product((A, B), repeat=k):
            if palabra.count(A) != k//2:
                continue
            lista = repartir(palabra)
            fechas.add(punto(lista, fichas, distribuida))
            g = lista.count(CORTO)
            for j in range(g+1):
                fija = [ENTRADA]+[CORTO]*j+list(palabra)+[CORTO]*(g-j)+[FINAL]
                fechas.add(punto(fija, fichas, agrupada))
        assert len(fechas) == 1
        h, s = fechas.pop()
        assert all(f and c for f, c in distribuida.values())
        if k >= 2:
            assert not any(f and c for f, c in agrupada.values())
            assert not set(agrupada).intersection(distribuida)
        for serie, datos in [('gatas_agrupadas', agrupada), ('gatas_repartidas', distribuida)]:
            totales = Counter(datos.values())
            print(k, h, s, serie, len(datos), totales[True, False]+totales[True, True],
                  totales[False, True]+totales[True, True], totales[True, True])
            yield fila(serie, k, h, datos)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, required=True)
    parser.add_argument('--salida', type=Path)
    args = parser.parse_args()
    if args.hasta < 1:
        parser.error('Se requiere al menos una letra')
    lineas = [json.dumps(f, separators=(',', ':')) for f in tablero(args.hasta)]
    if args.salida:
        args.salida.write_text('\n'.join(lineas)+'\n', encoding='utf-8')
