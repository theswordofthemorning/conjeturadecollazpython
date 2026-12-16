"""Comprobar las llamadas a H, construir la tabla de descenso y escribir el módulo de Lean."""
from argparse import ArgumentParser
from collections import deque
from fractions import Fraction
from pathlib import Path
from caminos_una_clase import seguir, arbol


def buscar(a, b):
    cola = deque([(a, b)])
    orden = {(a, b): ''}
    while cola and len(orden) < 18000:
        p = cola.popleft()
        for i in (1, 2, 4, 5, 8, 9, 7, 6, 3, 0):
            q = seguir(12, 11, p, i)
            if q is None or q in orden:
                continue
            if i >= 6:
                x, y = min(q, p)
                if x > a*9 or y > b*9:
                    continue
            if q[0] > a*1024:
                continue
            orden[q] = orden[p]+str(i)
            if q[0] <= a and (q[1] < b or q[1] == b == 1 and q[0] < a):
                return orden[q]
            cola.append(q)


def construir():
    faltan = list(range(1, 13))
    listos = {}
    for i in range(26):
        a = 12 << i
        falta = []
        for b in faltan:
            w = buscar(a, b)
            if w:
                listos[a, b] = w
            else:
                falta.extend([b, b+a])
        if not falta:
            return listos
        faltan = falta
    raise ValueError(faltan)


def comprobar(tabla, salida=None):
    codigo = ['import IndiceOnce', 'namespace IndiceOnce',
              'set_option maxHeartbeats 8000000', 'set_option maxRecDepth 20000']
    llamadas = []
    for (a, b), w in tabla.items():
        p = [(a, b)]
        for i in w:
            q = seguir(12, 11, p[-1], int(i))
            assert q is not None
            if int(i) >= 6:
                u, v = min(q, p[-1])
                llamadas.append((Fraction(u, a), Fraction(v, b), u-9*a, v-9*b))
            p.append(q)
        x, y = p[-1]
        assert x <= a and (y < b or y == b == 1 and x < a)
        codigo.extend([f'theorem via_{a}_{b} : Hoja {a} {b} :=',
                       f'  cert {p[-1]} {p[1:-1]} (by decide +kernel) (by decide)'])
    print('hojas, módulo máximo, aristas, consultas, razón máxima y margen en la constante')
    print(len(tabla), max(a for a, _ in tabla), sum(map(len, tabla.values())), len(llamadas),
          max(max(r, s) for r, s, _, _ in llamadas), max(d for _, _, _, d in llamadas))
    codigo += ['theorem nueve : Tabla := by', '  intro b hb hu']
    for b in range(1, 13):
        codigo += [f'  by_cases e{b} : b={b}', f'  · rw [e{b}]', '    exact '+arbol(tabla, 12, b)]
    codigo += ['  omega', '#print axioms nueve', 'end IndiceOnce', '']
    if salida:
        assert all(c <= 0 and d < 0 for _, _, c, d in llamadas)
        salida.write_text('\n'.join(codigo), encoding='utf8')


def main():
    p = ArgumentParser()
    p.add_argument('--ruta', type=Path, required=True)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--buscar', action='store_true')
    args = p.parse_args()
    anterior = (args.ruta / 'caminos_una_clase_20261215.txt').read_text(encoding='utf8')
    comprobar({(int(a), int(b)): w for m, r, a, b, w in map(str.split, anterior.splitlines())
               if (m, r) == ('12', '11')})
    filas = (args.ruta / 'consultas_nueve_20261215.txt').read_text(encoding='utf8')
    tabla = {(int(a), int(b)): w for a, b, w in map(str.split, filas.splitlines())}
    assert len(tabla) == len(filas.splitlines())
    if args.buscar:
        assert construir() == tabla
    comprobar(tabla, args.destino)


if __name__ == '__main__':
    main()
