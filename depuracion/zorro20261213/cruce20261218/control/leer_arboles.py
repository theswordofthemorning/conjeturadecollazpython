"""Leer las hojas del certificado exportado sin importar el buscador de la fase 2."""
import argparse
from collections import Counter
from pathlib import Path
import re


MODULO = 589824
BINARIO = 65536
RAICES = (3, 7, 15, 19, 27, 31)
HOJA = re.compile(r'\.partir|\.abierta|\.regla (\d+) (\d+) ⟨(\d+), (\d+)⟩')


def tramo(a, b, k, clasico):
    """Una forma para todo t. Exige que el sitio inicial tenga paridad fija en cada paso."""
    for _ in range(k):
        assert a % 2 == 0
        if b % 2:
            a, b = 3 * a, 3 * b + 1
            if clasico:
                continue
        a, b = a // 2, b // 2
    return a, b


def hojas(texto, raiz):
    bloque = texto.split(f'def arbol{raiz} : Arbol :=\n', 1)[1].split('\ntheorem', 1)[0]
    assert not HOJA.sub('', bloque).replace('(', '').replace(')', '').strip()
    pila = [(36, raiz, 2)]
    for token in HOJA.finditer(bloque):
        m, r, profundidad = pila.pop()
        assert 0 < r < m == 9 * 2**profundidad
        if token[0] == '.partir':
            assert profundidad < 16
            pila.extend([(2 * m, r + m, profundidad + 1),
                         (2 * m, r, profundidad + 1)])
        elif token[0] == '.abierta':
            assert m == MODULO
            yield m, r, profundidad, 'abierta'
        else:
            i, j, a, b = map(int, token.groups())
            assert 0 <= a <= m and 1 <= b < r
            assert tramo(m, r, i, True) == tramo(a, b, j, True)
            assert i or j
            tipo = 'bajada' if j == 0 else ('visita' if i else 'antepasado')
            yield m, r, profundidad, tipo
    assert not pila


def quince(abiertas):
    # Trabajar con el parámetro del resto binario, antes de imponer su cifra ternaria.
    filas = [
        (39423, 35522, 59049, 35521, 0),
        (52223, 47055, 34992, 27883, 4),
        (59135, 53283, 39366, 35521, 1),
    ]
    retiradas = set()
    for r, a, l, b, i in filas:
        assert 0 < b < r and 0 < l <= BINARIO
        assert r % 4 == 3 and 0 < r // 4 < r
        assert tramo(BINARIO, r, 16, False) == (3 * 59049, 3 * a - 1)
        assert tramo(l, b, i, False) == (59049, a - 1)
        assert tramo(BINARIO // 4, r // 4, 14, False) == (9 * 59049, 9 * a - 1)
        familia = {v for v in abiertas if v % BINARIO == r}
        assert {v % 9 for v in familia} == {0, 1, 3, 6, 7}
        assert len(familia) == 5 and familia.isdisjoint(retiradas)
        retiradas.update(familia)
    return retiradas


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean', type=Path, required=True)
    parser.add_argument('--padres', type=Path, required=True)
    args = parser.parse_args()
    texto = args.lean.read_text()
    marcas = {}
    conteo = Counter()
    cubiertas = Counter()
    for raiz in RAICES:
        for m, r, profundidad, tipo in hojas(texto, raiz):
            conteo[profundidad, tipo] += 1
            cubiertas[profundidad, tipo] += MODULO // m
            for x in range(r, MODULO, m):
                assert x not in marcas and x % 36 == raiz
                marcas[x] = tipo
    assert set(marcas) == {i for i in range(MODULO) if i % 12 in (3, 7)}
    abiertas = {v for v, tipo in marcas.items() if tipo == 'abierta'}
    assert len(abiertas) == 6815
    assert all(i % 9 in (0, 1, 3, 6, 7) for i in abiertas)
    assert set(Counter(i % BINARIO for i in abiertas).values()) == {5}
    retiradas = quince(abiertas)
    padres = [int(x.split()[0]) for x in args.padres.read_text().splitlines()]
    assert padres == sorted(abiertas - retiradas)
    print('nivel,tipo,hojas,restos')
    print('base,ley,0,' + str(MODULO - len(marcas)))
    for h, tipo in sorted(conteo):
        print(h, tipo, conteo[h, tipo], cubiertas[h, tipo], sep=',')
    for tipo in sorted(set(marcas.values())):
        print('arboles', tipo, sum(n for (i, t), n in conteo.items() if t == tipo),
              sum(n for (i, t), n in cubiertas.items() if t == tipo), sep=',')
    print('fase3,retirada,3,' + str(len(retiradas)))
    print('fase3,abierta,6800,' + str(len(padres)))


if __name__ == '__main__':
    main()
