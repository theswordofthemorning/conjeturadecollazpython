"""Verificar ambas tablas de hijas y la carga de una consulta fija."""
from argparse import ArgumentParser
from fractions import Fraction
from math import lcm
from pathlib import Path

from banda_once import construir
from caminos_una_clase import seguir, arbol


def revisar(ruta, desfase, buscar):
    nombre = 'dos_hijas_20261215.txt' if desfase else 'banda_once_20261215.txt'
    filas = (ruta / nombre).read_text(encoding='utf8').splitlines()
    tabla = {(int(a), int(b)): w for a, b, w in map(str.split, filas)}
    assert len(tabla) == len(filas)
    if buscar:
        assert construir(36 if desfase else 12, desfase) == tabla
    modulo = lcm(*(a for a, b in tabla))
    assert all(0 < b <= a for a, b in tabla)
    assert all(sum((i-b) % a == 0 for a, b in tabla) == 1 for i in range(modulo))
    consultas = []
    razones = []
    caminos = {}
    for (a, b), w in tabla.items():
        p = [(a, b)]
        for i in w:
            q = seguir(12, 11, p[-1], int(i))
            assert q is not None
            if int(i) >= 6:
                u, v = min(p[-1], q)
                assert u > 0 and u % 12 == 0 and v % 12 == 11 and v > 0
                consultas.append((u, v))
                razones.extend((Fraction(u, a), Fraction(v, b)))
            p.append(q)
        assert p[-1] == (2*a, 2*b-desfase)
        caminos[a, b] = p[1:-1]
    print(desfase, len(tabla), modulo, sum(map(len, tabla.values())), len(consultas),
          min(razones), max(razones))
    return caminos, consultas


def cotejar(consultas):
    # Cada solución tiene una consulta con máximo módulo binario y otra
    # con máximo módulo ternario. Probar sólo pares de esos dos restos.
    datos = []
    for u, v in consultas:
        a = u & -u
        b = u//a
        j = b
        while j % 3 == 0:
            j //= 3
        assert j == 1
        datos.append((a, b, v))
    dos = {(a, v % a) for a, b, v in datos}
    tres = {(b, v % b) for a, b, v in datos}
    return max(sum(a <= m and b <= n and (v-r) % a == 0 and (v-s) % b == 0
                   for a, b, v in datos) for m, r in dos for n, s in tres)


def capacidad(consultas):
    # En q=12k+11 sólo hay que cruzar los restos k de un período.
    periodo = lcm(*(u//12 for u, v in consultas))
    cargas = bytearray(periodo)
    for u, v in consultas:
        for k in range((v//12) % (u//12), periodo, u//12):
            cargas[k] += 1
    assert sum(cargas) == sum(periodo*12//u for u, v in consultas)
    maximo = max(cargas)
    q = 12*cargas.index(maximo)+11
    assert sum((q-v) % u == 0 for u, v in consultas) == maximo
    print('período en k, capacidad, primer q con esa carga modular')
    print(periodo, maximo, q)
    assert maximo == cotejar(consultas) == 27


def generar(caminos, destino):
    codigo = ['import DosHijas', 'namespace IndiceOnce.Hijas',
              'set_option maxHeartbeats 8000000', 'set_option maxRecDepth 20000']
    for (a, b), p in caminos.items():
        codigo += [f'theorem via_{a}_{b} : Hoja {a} {b} :=',
                   f'  cert (by decide) {p} (by decide +kernel)']
    codigo += ['theorem ochentaOcho : Tabla := by', '  intro b hb hu']
    for b in range(1, 37):
        codigo += [f'  by_cases e{b} : b={b}', f'  · rw [e{b}]',
                   '    exact '+arbol(caminos, 36, b)]
    codigo += ['  omega', '#print axioms ochentaOcho',
               'theorem hija {a : Nat} (ha : 0<a) (h : Zona a) : Banda.Une a (2*a-1) :=',
               '  impar ochentaOcho ha h', '#print axioms hija', 'end IndiceOnce.Hijas', '']
    destino.write_text('\n'.join(codigo), encoding='utf8')


def main():
    p = ArgumentParser()
    p.add_argument('--ruta', type=Path, required=True)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--buscar', action='store_true')
    args = p.parse_args()
    print('desfase, hojas, módulo, aristas, consultas, razones extremas')
    _, pares = revisar(args.ruta, 0, args.buscar)
    caminos, impares = revisar(args.ruta, 1, args.buscar)
    generar(caminos, args.destino)
    capacidad(pares+impares)


if __name__ == '__main__':
    main()
