"""Rehacer PIP en los índices físicos y contar las salidas por congruencias."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json
import re

from control_cortes import desde_origenes
from verificar_bloques import avanza, clasificar
from verificar_desplazados import encuentros, revisar_origenes


def bloques():
    # Para X=8b+2 en el corte 16, T³X=3b+1. Cuando éste es impar,
    # b=2c y T⁴X+1=9c+3. Reconstruir las clases de X mod 2^21.
    grupos = [bytearray(1 << 18) for _ in range(6)]
    for b in range(1 << 18):
        if b%2:
            i = 0
        else:
            y = 9*(b//2)+3
            a = (y & -y).bit_length()-1
            if a == 0:
                i = 1
            elif a >= 16:
                i = 5
            elif (3**a*(y >> a))%4 == 1:
                i = 2 if a <= 2 else 3
            else:
                i = 4
        grupos[i][b] = 4
    return [int.from_bytes(g, 'little') for g in grupos]


def contar(grupos, activos):
    por_grupo = [(m & activos).bit_count() for m in grupos]
    resto = por_grupo.pop()
    return [2*v+(resto if i >= 3 else 0) for i, v in enumerate(por_grupo)]


def verificar(ruta, pendientes):
    padres = sorted(json.loads(pendientes.read_text()))
    objetivos = {r for r in padres if avanza(r, 16)[1] == 11}
    tabla = revisar_origenes(128, padres, ruta)
    marcas = encuentros(21, 128)
    b = {r%65536 for r in objetivos}
    previos = desde_origenes({n+65536*i for n in b for i in range(8)}, 19)
    grupos = bloques()
    total = Counter()
    solape = Counter()
    formal = []
    for r, tipo, n, m, j, k, antes in map(json.loads, (ruta/'prefijos_pip_20261215.jsonl').read_text().splitlines()):
        objetivos.remove(r)
        assert 0 < n < 9 << 20 and n%589824 == r
        assert avanza(n, 16)[0]%8 == 2 and avanza(n, 19)[0]%2 == 1
        y, w = avanza(n, 20)
        assert w == 13 and y%3 == 2 and y < 2*n
        binario = any(previos[n%(1 << 19)])
        assert binario == (tipo == 'F')
        assert clasificar(n, 20, y, 15) == 2*int(binario)
        assert clasificar(n, 20, y//3, 14) == 2
        if tipo != 'I':
            z, v = avanza(m, j)
            p = 15+int(not binario)
            assert 0 < m < n and z == (y if binario else 3*y+2)
            assert v <= p and 2**j*3**(p-v) <= 9 << 20
        if binario:
            assert k is None
            ocupadas = -1
        else:
            assert tabla[r]
            assert 9*(y+1) <= 16*n and 9*3**15 <= 16*(9 << 20)
            ocupadas = 0
            for d in tabla[r]:
                ocupadas |= marcas[d]
            z = n
            for h in range(20, 38):
                if not avanza(z, h)[0]%2:
                    z += 9 << h
            assert z == n+(9 << 20)*k
            v, u = avanza(z, 38)
            assert u == 31 and not clasificar(z, 38, v, 33)
            if tipo == 'C':
                formal.append([n, m, j, k])
            else:
                assert m is None and j is None and not clasificar(z, 38, 3*v+2, 34)
            a = n%(9 << 19)
            assert not clasificar(a, 19, avanza(a, 19)[0], 14)
            b = n+(9 << 19) if n < 9 << 19 else n-(9 << 19)
            assert avanza(b, 20)[0] < b and avanza(b, 20)[1] == 12
        assert antes == contar(grupos, ocupadas), (r, antes, contar(grupos, ocupadas))
        for i, u in enumerate(contar(grupos, -1)):
            key = 5*'FCI'.index(tipo)+i
            total[key] += u
            solape[key] += antes[i]
    assert not objetivos
    filas = re.findall(r'⟨(\d+), (\d+), (\d+), (\d+)⟩', (ruta/'VeintiseisPIP.lean').read_text())
    assert formal == [list(map(int, f)) for f in filas] and len(formal) == 26
    aumentos = Counter()
    for fila in map(json.loads, (ruta/'cruce_pip_20261215.jsonl').read_text().splitlines()):
        i = fila['indice']
        u, v = total.pop(i), solape.pop(i)
        assert (fila['total'], fila['copa']) == (u, v)
        assert (fila['formula'], fila['ambas']) == ((u, v) if i < 14 else (0, 0))
        aumentos['sin enlace en esta regla' if i == 14 else
                 'en pie' if i%5 >= 3 else 'descenso'] += u-v
    assert not total and not solape
    print('Cuentas por origen', aumentos)
    masa = Fraction(aumentos['en pie']+aumentos['descenso'], 6800 << 22)
    print('Unión con la anterior', Fraction(85514500495703, 233646220902400)+masa)
    print('Coinciden la tabla Lean, las progresiones y los quince cruces.')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    parser.add_argument('--pendientes', type=Path, required=True)
    args = parser.parse_args()
    verificar(args.ruta, args.pendientes)
