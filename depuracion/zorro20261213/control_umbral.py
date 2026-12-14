"""Dos entradas forzadas, un mismo grafo de llegada y sus pendientes mínimas."""
from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from fractions import Fraction
import json
from pathlib import Path

from control_coste import inversa, recuperar, ruta, transiciones
from control_reinicios import paso

PAR = (0, 7, 2, False)
FIN = (0, 0, 0, False)
CAJAS = [(20, 6, 119430139, 27, 18, 344736013), (29, 4, 15355, 16, 11, 41512)]
S20 = Fraction(3**18, 2**27)
S29 = Fraction(3**11, 2**16)


def grafo(cota, presupuesto):
    nodos = inversa(2, cota, presupuesto)
    hijos = {FIN: []}
    for k, c, d in sorted(nodos):
        if (k, c) == (0, 0):
            continue
        for alto in (False, True):
            e = k, c, d, alto
            hijos[e] = []
            for w, f in transiciones(*e, presupuesto):
                if w[:3] in nodos:
                    destino = FIN if w[:3] == FIN[:3] else w
                    hijos[e].append((destino, int(f > 1)))
    return hijos


def umbrales(hijos):
    atras = defaultdict(list)
    for e, aristas in hijos.items():
        for w, a in aristas:
            atras[w].append((e, a))
    q, testigos = {FIN: Fraction(1)}, {FIN: ''}
    cola = deque([FIN])
    while cola:
        w = cola.popleft()
        for e, a in atras[w]:
            candidato = max(Fraction(1), 2*q[w]/3**a)
            if e not in q or candidato < q[e]:
                q[e] = candidato
                testigos[e] = str(a)+testigos[w]
                cola.append(e)
    # Certificados de necesidad y suficiencia independientes del orden de cálculo.
    assert q.keys() == hijos.keys()
    for e, aristas in hijos.items():
        assert all(q[e] <= max(1, 2*q[w]/3**a) for w, a in aristas)
        s, actual = q[e], e
        for bit in testigos[e]:
            actual, = (w for w, a in hijos[actual] if a == int(bit))
            s *= Fraction(3**int(bit), 2)
            assert s >= 1
        assert actual == FIN
    return q, testigos


def alcanzables(hijos, e):
    lista = [e]
    vistos = set(lista)
    for u in lista:
        for w, _ in hijos[u]:
            if w not in vistos:
                lista.append(w)
                vistos.add(w)
    return {u: hijos[u] for u in lista}


def forzar(ficha):
    cota, d, r, j, p, z = ficha
    hijos = grafo(cota, d)
    q, _ = umbrales(hijos)
    e, = [(1, -1, i, True) for i in range(d+1)
          if (1, -1, i, True) in q and 2*q[1, -1, i, True] <= 3]
    assert e[2] == d
    palabra, s = '1', Fraction(3, 2)
    for _ in range(j-1):
        opciones = [(w, a) for w, a in hijos[e] if s*3**a >= 2*q[w]]
        assert len(opciones) == 1
        e, a = opciones[0]
        palabra += str(a)
        s *= Fraction(3**a, 2)
    assert e == PAR and s == Fraction(3**p, 2**j)
    assert recuperar(palabra) == r
    x, y, a, b = r, r+1, 0, 0
    for i, bit in enumerate(palabra, 1):
        assert x % 2 == int(bit)
        a, b = a+x % 2, b+y % 2
        x, y = paso(x), paso(y)
        assert 2**i <= 3**a and 3**max(a, b) <= 16*2**i
    assert (x, y, a, b) == (z, z+7, p, p)
    return palabra, alcanzables(hijos, PAR), q


def comun(verbose=False):
    a, g, q = forzar(CAJAS[0])
    b, otro, t = forzar(CAJAS[1])
    assert g == otro and len(g) == 23 and sum(e[2] == 2 for e in g) == 20
    assert all(q[e] == t[e] for e in g)
    assert S20/S29 == Fraction(2187, 2048)
    assert CAJAS[0][-1]-CAJAS[1][-1] == 27*12766463 and 12766463 % 3
    assert all(len(g[e]) == 1 for e in g if e[0] == 2)
    if verbose:
        print('entradas, estados inversos orientados', a, len(q), b, len(t))
        print('estado, umbral, destinos por bit del izquierdo')
        for i, e in enumerate(g):
            print(i, e, q[e], [(bit, list(g).index(w)) for w, bit in g[e]])
    return a, b, g


def comprobar_cola():
    g = grafo(0, 2)
    q, palabras = umbrales(g)
    assert len(g) == 113
    actual = {e for e in g if e[2] == 2}
    maximos = []
    for _ in range(9):
        maximos.append(max(abs(e[1]) for e in actual))
        anterior = actual
        actual = {w for e in actual for w, _ in g[e]}
    assert maximos == [41, 29, 29, 20, 20, 19, 19, 19, 19] and anterior == actual
    print('tope por tiempo desde el antepenúltimo 00 y estados finales', maximos, len(actual))
    ejemplo = 85985504888804563963
    via = list(ruta(ejemplo, 68))
    assert via[59][0][2]+2 == via[-1][0][2] == via[58][0][2]+3
    assert [e[1] for e, *_ in via[59:]] == [41, 19, 29, 13, 20, 10, 5, 1, 0]
    assert max(e[0] for e, *_ in via) == 2 and min(s for _, s, *_ in via) >= 1
    # Un segundo recorrido alcanza 19 con más de cinco pasos desde el corte.
    e = (2, -19, 2, True)
    a, _, sub = comun()
    prefijo = a+'01011011011111'
    estado, nivel = PAR, S20
    for bit in prefijo[len(a):]:
        estado, = (w for w, u in sub[estado] if u == int(bit))
        nivel *= Fraction(3**int(bit), 2)
    assert estado == e and nivel >= q[e]
    palabra = prefijo+palabras[e]
    r = recuperar(palabra)
    visita = list(ruta(r, len(palabra)))
    corte, = [j for j in range(1, len(visita)) if visita[j][0][2] == 4 > visita[j-1][0][2]]
    assert len(prefijo)-1 >= corte+5 and visita[len(prefijo)-1][0][1] == -19
    assert max(e[0] for e, *_ in visita) == 2 and min(s for _, s, *_ in visita) >= 1
    print('testigos, h n corte y visita', 68, ejemplo, 60, 60,
          len(palabra), r, corte+1, len(prefijo), prefijo[len(a):])


def medir(hasta):
    comprobar_cola()
    a, b, g = comun(True)
    # Verificar la pérdida antes de volver a (1,11) en una de las dos entradas.
    for base, sobrevive in [(S20, True), (S29, False)]:
        e, s, perdida = PAR, base, None
        for i, bit in enumerate('011011100101', 1):
            e, = (w for w, u in g[e] if u == int(bit))
            s *= Fraction(3**int(bit), 2)
            if s < 1 and perdida is None:
                perdida = i
        assert e == (1, 11, 2, False) and perdida == (None if sobrevive else 11)
        if sobrevive:
            assert s >= Fraction(4, 3)
    # Una sola cuenta para ambas entradas. Bandera 1 para F20 y 2 para F29,
    # 4 y 8 para los topes 16 en cada entrada, 16 y 32 para los topes 18.
    actual = Counter({(PAR, 0, 63): 1})
    listas = {(PAR, 0, 63): ['']}
    for h in range(1, hasta+1):
        siguiente = Counter()
        palabras = defaultdict(list)
        for (e, p, mascara), cuenta in actual.items():
            for w, bit in g[e]:
                t = p+bit
                k, _, _, alto = w
                maximo = t+(0 if alto else k)
                controles = (3**(18+t) >= 1 << (27+h), 3**(11+t) >= 1 << (16+h),
                             3**(18+maximo) <= 1 << (31+h), 3**(11+maximo) <= 1 << (20+h),
                             3**(18+maximo) <= 18 << (27+h), 3**(11+maximo) <= 18 << (16+h))
                nueva = mascara & sum(1 << i for i, ok in enumerate(controles) if ok)
                clave = w, t, nueva
                siguiente[clave] += cuenta
                if h <= 40:
                    palabras[clave].extend(x+str(bit) for x in listas[e, p, mascara])
        listas, actual = palabras, siguiente
        finales = Counter()
        for (e, t, m), cuenta in actual.items():
            if e != FIN:
                continue
            assert not m & 2 or m & 1
            assert not m & 4 or m & 8
            assert not m & 16 or m & 32
            assert not (m & 1 and m & 4 or m & 2 and m & 8)
            finales[m] += cuenta
            if h <= 40:
                assert len(listas[e, t, m]) == cuenta
                for texto in listas[e, t, m]:
                    valores = []
                    for j, prefijo in enumerate((a, b)):
                        r = recuperar(prefijo+texto)
                        camino = list(ruta(r, len(prefijo)+h))
                        assert camino[-1][0][2] == CAJAS[j][1]
                        assert max(e[0] for e, *_ in camino) == 2
                        assert max(abs(e[1]) for e, *_ in camino) == CAJAS[j][0]
                        assert (min(f[1] for f in camino) >= 1) == bool(m & (1 << j))
                        assert (max(max(f[1:3]) for f in camino) <= 16) == bool(m & (4 << j))
                        assert (max(max(f[1:3]) for f in camino) <= 18) == bool(m & (16 << j))
                        x = r
                        for _ in camino:
                            x = paso(x)
                        valores.append(x)
                    assert (valores[0]-valores[1]) % 3**(t+3) == 0
                    assert (valores[0]-valores[1]) % 3**(t+4) != 0
        if not finales:
            continue
        n = sum(finales.values())
        for tope, bandera in [(16, 4), (18, 16)]:
            resultados = []
            for j, cota in enumerate((20, 29)):
                f = sum(t for m, t in finales.items() if m & (1 << j))
                c = sum(t for m, t in finales.items() if m & (bandera << j))
                ambas = sum(t for m, t in finales.items() if m & (1 << j) and m & (bandera << j))
                resultados += [f, c, ambas]
                yield dict(serie='siete_'+str(tope), fecha='2026-12-14', indice=cota, plazo=h,
                           total=n, formula=f, copa=c, ambas=ambas)
            if h in (10, 33, 34, 37, 40, 50, 64, 100, 150, hasta):
                print('tope h total F C ambas para 20 y 29', tope, h, n, *resultados)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, choices=range(40, 173), required=True)
    parser.add_argument('--salida', type=Path)
    args = parser.parse_args()
    filas = list(medir(args.hasta))
    if args.salida:
        args.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                               encoding='utf-8')
