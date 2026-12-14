"""Reconstruye el autómata y contrasta los extremos de todos los pesos del atajo T."""
from argparse import ArgumentParser
from itertools import product

from control_cuenta_camaleonas import ciclos, minimo, palabra, paso, realizar


def automata():
    todas = frozenset(ciclos())
    estados = [frozenset()]
    aristas = []
    for i, estado in enumerate(estados):
        for bit in (0, 1):
            posibles = frozenset(paso(g) for g in estado if g % 2 == bit)
            coste = int(not posibles)
            if coste:
                posibles = frozenset(paso(g) for g in todas if g % 2 == bit)
            if posibles not in estados:
                estados.append(posibles)
            aristas.append((i, estados.index(posibles), bit, coste))
    return estados, aristas


def largo_camino(aristas, a, b, c):
    """Ganancia a por tramo, menos b por impar y c por par."""
    n = len(aristas)//2
    valores = [0] + [-10*n]*(n-1)
    for _ in range(n):
        antes = valores.copy()
        for i, j, bit, coste in aristas:
            valores[j] = max(valores[j], valores[i] + a*coste - (b if bit else c))
        if valores == antes:
            return valores
    raise ArithmeticError('La tabla de cotas no se estabilizó')


def imprimir_tabla(estados, aristas):
    tablas = [largo_camino(aristas, *fila) for fila in
              [(3, 2, 1), (8, 1, 7), (1, 0, 2), (4, 1, 3)]]
    print('def fila (s : Fin 29) : Fila :=')
    print('  match s.val with')
    for i, estado in enumerate(estados):
        destino = [aristas[2*i+b][1] for b in range(2)]
        valores = [t[i] for t in tablas]
        parte = ', '.join(map(str, [sorted(-g for g in estado)] + destino + valores))
        print(f'  | {i} => ⟨{parte}⟩')
    print('  | _ => ⟨[], 1, 2, 0, 0, 0, 0⟩')


def maximo(q, e):
    if not e:
        return int(q > 0)
    if q <= e:
        return (2*q+e+2)//3
    if q <= e+3:
        return e
    return min(2*e+1, (q+7*e+7)//8)


def extremos(hasta, aristas):
    actual = {(0, 0): 1}
    total = 0
    for j in range(1, hasta+1):
        siguiente = {}
        for (s, q), mascara in actual.items():
            for _, t, b, k in aristas[2*s:2*s+2]:
                clave = t, q+b
                siguiente[clave] = siguiente.get(clave, 0) | (mascara << k)
        actual = siguiente
        modos = [0]*(j+1)
        for (_, q), mascara in actual.items():
            modos[q] |= mascara
        directos = {sum(palabra(g, j)) for g in ciclos()}
        for q, posibles in enumerate(modos):
            e = j-q
            inferior = 1 if q in directos else max(2, (e-4*(q//7)-(q%7)//3+2)//3)
            superior = maximo(q, e)
            assert posibles == (1 << (superior+1)) - (1 << inferior), (j, q, posibles)
            total += 1
    return total


def leer(bits, aristas):
    s = m = 0
    for b in bits:
        _, s, _, k = aristas[2*s+b]
        m += k
    return m


def cotejar(hasta, aristas):
    referencias = [palabra(g, hasta) for g in ciclos()]
    n = 0
    for j in range(hasta+1):
        for bits in product((0, 1), repeat=j):
            assert leer(bits, aristas) == minimo(bits, referencias)
            n += 1
    return n


def bajar(bits, aristas):
    """Levanta la palabra hasta un origen grande y contrasta sitio por sitio."""
    j = len(bits)
    z = realizar(bits)
    x = z + ((3**j >> j)+1)*(1 << j)
    if x % 3 == 0:
        x += 1 << j
    y = x
    assert x > 3**j and x % 3
    for b in bits:
        assert y >= x and b == y % 2
        y = paso(y)
    assert y < x <= 2*y
    return leer(bits, aristas)


def testigos(aristas, escalas):
    for a in escalas:
        inferior = 1 << (10*a)
        superior = 3**(9*a)
        n = 0
        while inferior <= superior:
            inferior *= 4
            superior *= 3
            n += 1
        assert n > 0 and inferior//4 <= superior//3
        bits = ((1,)*9+(0,))*a + (1, 0)*n
        r = bajar(bits, aristas)
        assert r == 2*a+n and 8*r+6*sum(bits) == 7*len(bits)
        print(f'Primera bajada con a={a}, n={n}, j={len(bits)}, q={sum(bits)}, R={r}')


def trayectorias(aristas, hasta, plazo):
    entradas = 0
    temprano = 0
    anticipadas = 0
    maximo_retraso = (0, 0)
    for x in range(1, hasta+1):
        s = r = q = 0
        y = suelo = x
        visitados = set()
        local = universal = None
        llegada = 0 if x == 1 else None
        for j in range(1, plazo+1):
            b = y % 2
            q += b
            _, s, _, k = aristas[2*s+b]
            r += k
            assert r <= maximo(q, j-q)
            if llegada is None:
                assert y > 1 and y not in visitados
                visitados.add(y)
                suelo = min(suelo, y)
                z = suelo//2
                assert z*(2**j*paso(y))**6*3**(8*r) <= (z+q)*x**6*3**(7*j+7)
                entradas += 1
            y = paso(y)
            if llegada is None and y == 1:
                llegada = j
            if universal is None and 161*j+350 < 400*r:
                universal = j
                temprano += int(llegada is None)
                if llegada is None and y >= x:
                    anticipadas += 1
            if 161*j+350+189*x.bit_length() <= 400*r and local is None:
                local = j
            if None not in (universal, local, llegada):
                break
        assert None not in (universal, local, llegada), (x, plazo)
        assert llegada <= local+80
        maximo_retraso = max(maximo_retraso, (local-llegada, x))
        if x == 27:
            print(f'27, umbral universal en j={universal}, certificado en j={local}, visita en j={llegada}')
    print(f'Orígenes 1…{hasta}, plazo {plazo}, prefijos simples={entradas}')
    print(f'Umbral universal antes de la visita={temprano}, de ellos aún en el origen o por encima={anticipadas}')
    print(f'Máximo (fecha del certificado menos primera visita, origen)={maximo_retraso}')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--tabla', action='store_true')
    parser.add_argument('--hasta', type=int)
    parser.add_argument('--cotejo', type=int)
    parser.add_argument('--inicios', type=int)
    parser.add_argument('--plazo', type=int)
    parser.add_argument('--escalas', type=int, nargs='+')
    args = parser.parse_args()
    estados, aristas = automata()
    assert len(estados) == 29
    if args.tabla:
        imprimir_tabla(estados, aristas)
        return
    if not all(i and i > 0 for i in (args.hasta, args.cotejo, args.inicios, args.plazo)) or not (
            args.escalas and min(args.escalas) >= 1):
        parser.error('Indicar --hasta, --cotejo, --inicios, --plazo y --escalas positivos')
    print(f'Estados={len(estados)}, transiciones={len(aristas)}')
    print(f'Palabras de 0 a {args.cotejo} bits, todos los cortes={cotejar(args.cotejo, aristas)}')
    print(f'Pares (j,q) con 1≤j≤{args.hasta} y 0≤q≤j, espectros completos={extremos(args.hasta, aristas)}')
    testigos(aristas, args.escalas)
    trayectorias(aristas, args.inicios, args.plazo)
    for j, q in [(70, 41), (654, 412), (569, 378), (449, 330)]:
        print(f'j={j}, q={q}, máximo del mínimo={maximo(q,j-q)}')


if __name__ == '__main__':
    main()
