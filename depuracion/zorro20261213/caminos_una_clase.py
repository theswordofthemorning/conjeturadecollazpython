"""Descender usando H en una sola progresión. Construir o certificar los caminos."""
from argparse import ArgumentParser
from collections import deque
from pathlib import Path

PASOS = ((4, -1, 1), (1, 1, 4), (3, 1, 4), (4, -1, 3),
         (2, 0, 3), (3, 0, 2), (2, 0, 1), (3, 0, 1), (1, 0, 2), (1, 0, 3))
CLASES = ((12, 7), (12, 11), (36, 3), (36, 15))


def seguir(m, r, origen, i):
    a, b = origen
    u, v, d = PASOS[i]
    x, j = divmod(u*a, d)
    y, k = divmod(u*b+v, d)
    if j or k or y <= 0:
        return
    if i >= 6:
        s, t = min(origen, (x, y))
        if s % m or t % m != r:
            return
    return x, y


def buscar(m, r, a, b, factor, nodos):
    cola = deque([(a, b)])
    previo = {(a, b): None}
    while cola and len(previo) < nodos:
        p = cola.popleft()
        for i in range(len(PASOS)):
            q = seguir(m, r, p, i)
            if q is None or q in previo:
                continue
            x, y = q
            if x > a*factor or y > a*factor+1:
                continue
            previo[q] = p, i
            if x <= a and (y < b or y == b == 1 and x < a):
                pasos = []
                while previo[q]:
                    q, i = previo[q]
                    pasos.append(str(i))
                return ''.join(reversed(pasos))
            cola.append(q)


def construir(m, r, factor, nodos, niveles):
    lineas = []
    abiertos = range(1, m+1)
    for k in range(niveles):
        a = m << k
        faltantes = []
        for b in abiertos:
            camino = buscar(m, r, a, b, factor, nodos)
            if camino:
                lineas.append(f'{m} {r} {a} {b} {camino}')
            else:
                faltantes.extend([b, a+b])
        if not faltantes:
            return lineas
        abiertos = faltantes
    raise ValueError((m, r, len(abiertos)))


def arbol(tabla, a, b):
    if (a, b) in tabla:
        return f'via_{a}_{b}'
    if a > max(u for u, _ in tabla):
        raise ValueError((a, b))
    return f'(partir {arbol(tabla, 2*a, b)} {arbol(tabla, 2*a, a+b)})'


def generar(m, r, tabla):
    ns = f'Caso{m}_{r}'
    codigo = [f'namespace {ns}']
    for (a, b), palabra in tabla.items():
        p = [(a, b)]
        for i in palabra:
            p.append(seguir(m, r, p[-1], int(i)))
            assert p[-1] is not None
        codigo.extend([f'theorem via_{a}_{b} : Familia {m} {r} {a} {b} :=',
                       f'  cert {p[-1]} {p[1:-1]} (by decide +kernel) (by decide)'])
    codigo.extend([f'theorem criterio : Todas ↔ Hip {m} {r} := by',
                   '  apply cerrar (by decide)', '  intro b hb hu'])
    for b in range(1, m+1):
        codigo.extend([f'  by_cases e{b} : b={b}', f'  · rw [e{b}]',
                       '    exact '+arbol(tabla, m, b)])
    codigo.extend(['  omega', '#print axioms criterio', f'end {ns}'])
    return codigo


def main():
    parser = ArgumentParser()
    parser.add_argument('--archivo', type=Path, required=True)
    parser.add_argument('--destino', type=Path)
    parser.add_argument('--buscar', action='store_true')
    args = parser.parse_args()
    if args.buscar:
        filas = []
        for m, r in CLASES:
            filas.extend(construir(m, r, 4096 if m == 12 else 10000,
                                   15000 if m == 12 else 30000, 11))
        args.archivo.write_text('\n'.join(filas)+'\n', encoding='utf8')
    if args.destino:
        datos = {k: {} for k in CLASES}
        for fila in args.archivo.read_text(encoding='utf8').splitlines():
            *c, palabra = fila.split()
            m, r, a, b = map(int, c)
            assert (a, b) not in datos[m, r]
            datos[m, r][a, b] = palabra
        codigo = ['import UnaClase', 'namespace UnaClase',
                  'set_option maxHeartbeats 8000000', 'set_option maxRecDepth 20000']
        for (m, r), tabla in datos.items():
            codigo.extend(generar(m, r, tabla))
        args.destino.write_text('\n'.join(codigo+['end UnaClase', '']), encoding='utf8')


if __name__ == '__main__':
    main()
