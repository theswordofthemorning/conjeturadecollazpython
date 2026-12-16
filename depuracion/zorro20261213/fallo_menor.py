"""Buscar caminos acotados en la clase estable y generar su prueba en Lean."""
from argparse import ArgumentParser
from collections import deque
from fractions import Fraction
from pathlib import Path

from caminos_una_clase import arbol, seguir


def camino(a, b):
    cola = deque([(a, b)])
    caminos = {(a, b): ''}
    while cola and len(caminos) < 8000:
        p = cola.popleft()
        for i in (1, 2, 4, 5, 8, 9, 7, 6, 3, 0):
            q = seguir(12, 3, p, i)
            if q is None or q in caminos or q[0] > 4096*a:
                continue
            if i >= 6:
                u, v = min(p, q)
                if u > 32*a or v >= 32*b:
                    continue
            caminos[q] = caminos[p]+str(i)
            if q[0] <= a and (q[1] < b or q[1] == b == 1 and q[0] < a):
                return caminos[q]
            cola.append(q)


def construir():
    pendientes = list(range(1, 37))
    tabla = {}
    for i in range(7):
        a = 36 << i
        faltan = []
        for b in pendientes:
            pasos = camino(a, b)
            if pasos:
                tabla[a, b] = pasos
            else:
                faltan.extend([b, a+b])
        pendientes = faltan
    assert not pendientes
    return tabla


def generar(archivo, destino, buscar):
    filas = archivo.read_text(encoding='utf8').splitlines()
    tabla = {(int(a), int(b)): w for a, b, w in map(str.split, filas)}
    assert len(tabla) == len(filas) and sum(Fraction(1, a) for a, b in tabla) == 1
    if buscar:
        assert construir() == tabla
    codigo = ['import FalloMenor', 'namespace FalloMenor',
              'set_option maxHeartbeats 8000000', 'set_option maxRecDepth 20000']
    consultas = []
    for (a, b), w in tabla.items():
        nodos = [(a, b)]
        for j in w:
            q = seguir(12, 3, nodos[-1], int(j))
            assert q is not None
            if int(j) >= 6:
                u, v = min(nodos[-1], q)
                assert u <= 32*a and v < 32*b
                consultas.append(max(Fraction(u, a), Fraction(v, b)))
            nodos.append(q)
        x, y = nodos[-1]
        assert x <= a and (y < b or y == b == 1 and x < a)
        codigo.extend([f'theorem via_{a}_{b} : Hoja {a} {b} :=',
                       f'  cert {nodos[-1]} {nodos[1:-1]} (by decide +kernel) (by decide)'])
    codigo += ['theorem completa : Tabla := by', '  intro b hb hu']
    for b in range(1, 37):
        codigo += [f'  by_cases e{b} : b={b}', f'  · rw [e{b}]', '    exact '+arbol(tabla, 36, b)]
    codigo += ['  omega', 'theorem descenso {k : Nat} (d : Dos k) (f : ¬Bien k) :',
               '    ∃ l, l < k ∧ ¬Bien l := menor completa d f',
               'theorem criterio : UnaClase.Todas ↔ ∀ k, Bien k ∨ Dos k := cierre completa',
               '#print axioms completa', '#print axioms descenso', '#print axioms criterio',
               'end FalloMenor', '']
    destino.write_text('\n'.join(codigo), encoding='utf8')
    print('Hojas, módulo máximo, aristas, consultas, máximo relativo')
    print(len(tabla), max(a for a, b in tabla), sum(map(len, tabla.values())),
          len(consultas), max(consultas))


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--archivo', type=Path, required=True)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--buscar', action='store_true')
    generar(**vars(p.parse_args()))
