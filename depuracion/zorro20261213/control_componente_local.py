"""Recuperar una cadena completa desde la primera marca de su componente."""
import argparse
from array import array
from collections import Counter, defaultdict

from control_cierre_techo import valor
from control_corte_inverso import niveles
from control_emparejar_fuente import grafo, separar
from control_regreso_total import exigir, paso
from control_techo_terminal import anadir, representante
from red_finita import indice_exterior


def fuentes(M):
    for x in range(3, M+1, 4):
        if x % 3 == 2:
            continue
        F = valor(x)
        if F % 4 == 3:
            exigir(F % 36 == 27, (x, F))
            yield x, F//36


def componente(M, n, h):
    """Diccionario de vértices y récords de índice, o None si sigue el árbol."""
    eventos = {}
    anterior = {}
    for i, capa in niveles(M, n, h):
        if i == h:
            return None
        actual = {}
        for x in capa:
            k = indice_exterior(0, x)
            cola = anterior[paso(x)] if i else ()
            marcas = cola if k is None else (k,)+tuple(l for l in cola if l > k)
            actual[x] = marcas
            if x <= M:
                exigir(x not in eventos and marcas[-1] == n, (x, n, M))
                eventos[x] = marcas
        anterior = actual
    return eventos


def reconstruir(M, n, h):
    datos = componente(M, n, h)
    if datos is None or not datos:
        return datos
    orden = sorted(datos)
    terminales = {}
    for x in orden:
        exigir((x+1) % (1 << h) != 0, (x, h))
        if x % 12 in (3, 7) and valor(x) % 4 == 3:
            terminales[valor(x)//36] = x
    exigir(n in terminales, (M, n))
    pares = {}
    for c in orden:
        if c % 24 != 17:
            continue
        k = c//24
        origen = terminales[k]
        d = 18*k+13
        otro = next(j for j in datos[d] if j >= k)
        a = b = None
        for y in orden:
            if y >= c:
                break
            etiqueta = next(j for j in datos[y] if j >= k)
            if etiqueta == k and a is None:
                a = y
            if etiqueta == otro and b is None:
                b = y
            if a is not None and b is not None:
                break
        exigir(a and b and a != b, (n, k, M, a, b))
        pares[origen] = max(a, b)
    cadena = [orden[0]]
    while cadena[-1] in pares:
        cadena.append(pares[cadena[-1]])
        exigir(len(cadena) <= len(terminales), cadena)
    exigir(cadena[-1] == terminales[n], (M, n, cadena))
    return datos, pares, cadena


def verificar(M, h):
    pares, entradas, cierres, _ = grafo((M-17)//24, -1)
    exigir(not cierres, cierres[:3])
    abiertos, circuitos = separar(pares, entradas)
    caminos = {c[-1]: c for c in abiertos}
    padre = array('I', [0, 1])
    for x in range(2, M+1):
        padre.append(x)
        anadir(padre, x)
    clases = defaultdict(set)
    for x in range(1, M+1):
        clases[representante(padre, x)].add(x)
    resumen = Counter()
    for s, n in fuentes(M):
        if 24*n+17 <= M:
            continue
        resumen['abiertas'] += 1
        r = reconstruir(M, n, h)
        if r is None:
            resumen['faltan'] += 1
            continue
        datos, aristas, cadena = r
        exigir(datos.keys() == clases[representante(padre, s)], (M, n))
        exigir(aristas == {y: pares[y] for y in datos if y in pares}, (M, n))
        exigir(cadena == caminos.get(s, [s]), (M, n, cadena))
        resumen['nodos'] += len(cadena)
        resumen['vertices'] += len(datos)
        resumen['aristas'] += len(aristas)
    exigir(resumen['abiertas'] == len(clases)-1, M)
    for ciclo in circuitos:
        s = max(ciclo, key=valor)
        n = valor(s)//36
        r = reconstruir(24*n+16, n, h)
        if r is None:
            resumen['pendientes'] += 1
            continue
        _, aristas, cadena = r
        i = ciclo.index(s)+1
        exigir(cadena == ciclo[i:]+ciclo[:i] and pares[s] == cadena[0], (M, ciclo))
        exigir(all(pares[x] == y for x, y in aristas.items()), (M, n))
        resumen['cerrados'] += len(cadena)
    print(M, h, *(resumen[k] for k in ('abiertas', 'faltan', 'nodos', 'vertices', 'aristas')),
          len(circuitos), resumen['pendientes'], resumen['cerrados'])


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--techos', type=int, nargs='+', required=True)
    p.add_argument('--profundidades', type=int, nargs='+', required=True)
    a = p.parse_args()
    exigir(min(a.techos) >= 1 and min(a.profundidades) >= 0, vars(a))
    print('M h abiertas faltan nodos vértices aristas circuitos pendientes nodos_circuito')
    for M in a.techos:
        for h in a.profundidades:
            verificar(M, h)


if __name__ == '__main__':
    main()
