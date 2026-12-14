"""Distancia exacta de la última entrada 00 a una primera fusión equilibrada."""
from argparse import ArgumentParser
from fractions import Fraction

from certificar_cajas import CAJAS, cerrar
from control_reinicios import avanzar, padres, paso
from control_empalmes import componer

CRECE = (34, 2778398715)
BAJA = (4, 3)
CAMBIO = (33, 4254793723)
FINALES = [(55, 22140327793349959), (75, 16049927424787879690175),
           (61, 1472006953789030368)]
COTAS = [12, 33, 21, 21]


def dentro(e, k_max, c_max):
    k, c = e
    return (not k_max or k <= k_max) and (not c_max or abs(c) <= c_max)


def cotas(k_max, c_max, tope):
    nodos = set(cerrar(k_max, c_max, 1))
    pendientes = {e: set(avanzar(*e)) & nodos for e in nodos}
    assert not pendientes.pop((1, 1))
    largo = {(1, 1): 1}
    while pendientes:
        listos = [e for e, hijos in pendientes.items() if hijos <= largo.keys()]
        assert listos, 'Hay un ciclo en el tramo final'
        for e in listos:
            largo[e] = 1+max(largo[a] for a in pendientes.pop(e))
    candidatas = {(k, 2*c): l for (k, c), l in largo.items()
                  if dentro((k, 2*c), k_max, c_max)}
    # Excluimos los posibles orígenes de un 00 demasiado temprano.
    cola = [e for e, l in candidatas.items() if l > tope]
    inicio = len(cola)
    vistos = set(cola)
    for k, c in cola:
        for e in [*padres(k, c), (k, 2*c)]:
            if not dentro(e, k_max, c_max) or (e[0] and e[1] % 3 == 0):
                continue
            assert e != (0, 1)
            if e == (0, 0) or e in vistos:
                continue
            assert (k, c) in avanzar(*e) or e == (k, 2*c)
            cola.append(e)
            vistos.add(e)
    print('K C nodos sin00 largo tras00 semillas clausura máximo',
          k_max, c_max, len(nodos), max(largo.values()), max(candidatas.values()),
          inicio, len(vistos), tope)
    return largo


def trayectoria(h, n, k_max, c_max, final, largo=None):
    x, y, p, q = n, n+1, 0, 0
    ult = 0
    u, v = 0, 1
    menor = mayor = Fraction(1)
    for i in range(1, h+1):
        a, b = x % 2, y % 2
        p, q = p+a, q+b
        x, y = paso(x), paso(y)
        k = abs(p-q)
        c = x-3**k*y if p > q else y-3**k*x if p < q else abs(x-y)
        if a+b == 0:
            assert (u, v) == (k, 2*c)
            ult, salida = i, (k, c)
        else:
            assert (k, c) in avanzar(u, v)
        u, v = k, c
        assert dentro((k, c), k_max, c_max)
        assert i == h or (x != y and (k or c > 1))
        menor = min(menor, Fraction(3**p, 2**i))
        mayor = max(mayor, Fraction(3**max(p, q), 2**i))
    if final:
        assert p == q and x == y and ult
        if largo is not None:
            assert largo[salida] == h-ult
    elif (h, n) == CAMBIO:
        assert q == p+1 and c == 2
    else:
        assert p == q+1 and c == -1
    return h-ult, min(p, q), x if p <= q else y, menor, mayor


def piezas():
    datos = {}
    for pieza in [CRECE, BAJA, CAMBIO]+FINALES:
        h, n = pieza
        final = pieza in FINALES
        _, s, z, minimo, maximo = trayectoria(h, n, 8 if final else 3,
                                               53206 if final else 188, final)
        assert minimo >= (Fraction(1, 40) if final else Fraction(1, 2))
        assert maximo < (1700 if final else 74)
        if pieza in (CRECE, CAMBIO):
            assert minimo == 1 and s == 21
        if pieza == BAJA:
            assert s == 1
        print('pieza h m mínimo acotado por 1 y máximo', h, s, minimo, maximo)
        datos[pieza] = (h-1, s, (n+1)//2, z)
    return datos


def medir(hasta):
    datos = piezas()
    sube, baja = Fraction(3**21, 2**33), Fraction(3, 8)
    assert 1 < sube < Fraction(39, 32) and 64 <= sube**22 < 208
    assert 208*Fraction(39, 16)*1700 < 1 << 20
    for (_, k, c, _), fin, tope in zip(CAJAS, FINALES+[FINALES[-1]], COTAS):
        largo = cotas(k, c, tope)
        assert trayectoria(*fin, k, c, True, largo)[0] == tope
        lista = [CRECE]*22
        w = sube**22
        for j in range(hasta+1):
            assert 64 <= w < 208
            if j in (0, hasta):
                cola = [fin] if fin[1] % 2 else [CAMBIO, fin]
                n, h, s, z = componer(lista+cola, datos)
                for r in (n, n+(1 << h)):
                    a, b, x, m, t = trayectoria(h, r, k, c, True, largo)
                    assert (a, b, m) == (tope, s, 1) and t < 1 << 20
                    assert x == z+(r != n)*3**s
                print('extras, plazo, peso, bits del origen, distancia', j, h, s, n.bit_length(), a)
            if w*baja >= 64:
                lista.append(BAJA)
                w *= baja
            else:
                lista.append(CRECE)
                w *= sube


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, choices=range(1, 101), required=True)
    medir(parser.parse_args().hasta)
