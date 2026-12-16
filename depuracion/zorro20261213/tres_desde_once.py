"""Convertir la consulta de la clase 11 en consultas de la clase 3."""
from argparse import ArgumentParser
from fractions import Fraction
from math import lcm
from pathlib import Path

from banda_once import camino
from caminos_una_clase import seguir, arbol
from dos_hijas import cotejar


def construir():
    a = 108
    abiertos = list(range(11, a, 12))
    tabla = {}
    for _ in range(4):
        pendientes = []
        for b in abiertos:
            for cfg in [(64, 8, 2000), (512, 32, 8000), (4096, 128, 20000), (2**16, 512, 45000)]:
                w = camino(a, b, *cfg, resto=3)
                if w:
                    tabla[a, b] = w
                    break
            else:
                pendientes.extend([b, a+b])
        if not pendientes:
            return tabla
        abiertos = pendientes
        a *= 2
    raise ValueError(abiertos)


def carga(consultas):
    periodo = lcm(*(u//12 for u, v in consultas))
    cargas = bytearray(periodo)
    for u, v in consultas:
        for i in range((v//12) % (u//12), periodo, u//12):
            cargas[i] += 1
    m = max(cargas)
    p = 12*cargas.index(m)+3
    assert m == sum((p-v) % u == 0 for u, v in consultas) == cotejar(consultas)
    print('Periodo, carga y primer p de carga modular máxima', periodo, m, p)


def generar(ruta, destino, buscar):
    filas = (ruta/'tres_desde_once_20261215.txt').read_text().splitlines()
    tabla = {(int(a), int(b)): w for a, b, w in map(str.split, filas)}
    assert len(tabla) == len(filas) == 14
    if buscar:
        assert construir() == tabla
    assert all(sum((q-b) % a == 0 for a, b in tabla) == (q % 12 == 11) for q in range(864))
    codigo = ['import TresDesdeOnce', 'namespace IndiceOnce.Tres',
              'set_option maxHeartbeats 8000000', 'set_option maxRecDepth 20000']
    consultas = []
    razones = []
    for (a, b), palabra in tabla.items():
        nodos = [(a, b)]
        for j in palabra:
            p = seguir(12, 3, nodos[-1], int(j))
            assert p is not None
            if int(j) >= 6:
                u, v = min(p, nodos[-1])
                consultas.append((u, v))
                razones.extend((Fraction(u, a), Fraction(v, b)))
            nodos.append(p)
        assert nodos[-1] == (2*a, 2*b)
        codigo.extend([f'theorem via_{a}_{b} : Hoja {a} {b} :=',
                       f'  cert {nodos[1:-1]} (by decide +kernel)'])
    codigo += ['theorem catorce : Tabla := by', '  intro b hb hu']
    for b in range(11, 109, 12):
        codigo += [f'  by_cases e{b} : b={b}', f'  · rw [e{b}]', '    exact '+arbol(tabla, 108, b)]
    codigo += ['  omega', '#print axioms catorce',
               'theorem estable : UnaClase.Todas ↔ ∀ k, Copa.Junta (9*k+2) (81*k+20) := criterio catorce',
               '#print axioms estable', 'end IndiceOnce.Tres', '']
    destino.write_text('\n'.join(codigo))
    print('Hojas, aristas, consultas, razones extremas', len(tabla), sum(map(len, tabla.values())),
          len(consultas), min(razones), max(razones))
    carga(consultas)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--ruta', type=Path, required=True)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--buscar', action='store_true')
    generar(**vars(p.parse_args()))
