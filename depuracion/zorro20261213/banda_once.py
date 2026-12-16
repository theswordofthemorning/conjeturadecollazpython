"""Caminos con consultas acotadas por ambos lados. Reproducir o validar la tabla."""
from argparse import ArgumentParser
from collections import deque
from fractions import Fraction
from pathlib import Path
from caminos_una_clase import seguir, arbol


def camino(a, b, alto, divisor, limite, desfase=0, modulo=12, resto=11):
    meta = (2*a, 2*b-desfase)
    colas = [deque([(a, b)]), deque([meta])]
    orden = [{(a, b): ''}, {meta: ''}]
    while len(orden[0])+len(orden[1]) < limite and all(colas):
        s = int(len(colas[1]) < len(colas[0]))
        p = colas[s].popleft()
        for i in [1, 2, 4, 5, 8, 9, 7, 6, 3, 0]:
            q = seguir(modulo, resto, p, i)
            if q is None or q in orden[s]:
                continue
            if i >= 6:
                x, y = min(q, p)
                if x > a*alto or y > b*alto or x*divisor < a or y*divisor < b:
                    continue
            if q[0] > a*alto*16:
                continue
            orden[s][q] = orden[s][p]+str(i)
            if q in orden[1-s]:
                return orden[0][q]+''.join('1032548967'[int(j)] for j in reversed(orden[1][q]))
            colas[s].append(q)


def construir(modulo=12, desfase=0):
    pendientes = list(range(1, modulo+1))
    tabla = {}
    for i in range(7):
        a = modulo << i
        falta = []
        for b in pendientes:
            for datos in [(24, 12, 700), (64, 32, 2000), (128, 64, 3500),
                          (256, 128, 5500), (1024, 256, 12000), (16384, 1024, 30000)]:
                w = camino(a, b, *datos, desfase=desfase)
                if w:
                    tabla[a, b] = w
                    break
            else:
                falta.extend([b, b+a])
        pendientes = falta
    assert not pendientes
    return tabla


def generar(tabla, salida):
    codigo = ['import BandaOnce', 'namespace IndiceOnce.Franja',
              'set_option maxHeartbeats 8000000', 'set_option maxRecDepth 20000']
    consultas = []
    for (a, b), w in tabla.items():
        p = [(a, b)]
        for i in w:
            q = seguir(12, 11, p[-1], int(i))
            assert q is not None
            if int(i) >= 6:
                x, y = min(p[-1], q)
                consultas.extend((Fraction(x, a), Fraction(y, b)))
            p.append(q)
        assert p[-1] == (2*a, 2*b)
        codigo.extend([f'theorem via_{a}_{b} : Hoja {a} {b} :=',
                       f'  cert {p[1:-1]} (by decide +kernel)'])
    codigo += ['theorem treintaCinco : Tabla := by', '  intro b hb hu']
    for b in range(1, 13):
        codigo += [f'  by_cases e{b} : b={b}', f'  · rw [e{b}]', '    exact '+arbol(tabla, 12, b)]
    codigo += ['  omega', '#print axioms treintaCinco',
               'theorem criterio : UnaClase.Todas ↔ ∀ K, ∃ Y, K≤Y ∧ Zona Y := bandas treintaCinco',
               '#print axioms criterio', 'end IndiceOnce.Franja', '']
    print('hojas, módulo máximo, aristas, consultas, razón mínima y máxima')
    print(len(tabla), max(a for a, _ in tabla), sum(map(len, tabla.values())),
          len(consultas)//2, min(consultas), max(consultas))
    salida.write_text('\n'.join(codigo), encoding='utf8')


def main():
    p = ArgumentParser()
    p.add_argument('--ruta', type=Path, required=True)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--buscar', action='store_true')
    args = p.parse_args()
    filas = (args.ruta / 'banda_once_20261215.txt').read_text(encoding='utf8')
    tabla = {(int(a), int(b)): w for a, b, w in map(str.split, filas.splitlines())}
    assert len(tabla) == len(filas.splitlines())
    if args.buscar:
        assert construir() == tabla
    generar(tabla, args.destino)


if __name__ == '__main__':
    main()
