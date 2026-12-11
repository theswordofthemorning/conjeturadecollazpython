"""Coteja los posibles testigos de pendiente en una referencia entera positiva."""
import argparse
from fractions import Fraction
from functools import lru_cache
from math import floor


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def primera_entrada(a, memoria, maximo):
    # Desde cada punto basta memorizar el primer sitio del prefijo al que llega.
    camino = []
    x = a
    while x not in memoria:
        if len(camino) >= maximo:
            raise ValueError(f"Tramo nuevo de {a} sin certificar en {maximo} pasos.")
        camino.append(x)
        x = paso(x)
    resultado = memoria[x]
    for x in reversed(camino):
        if resultado is not None:
            destino, reloj, impares = resultado
            resultado = destino, reloj+1, impares+x%2
        memoria[x] = resultado
    return resultado


@lru_cache(maxsize=100000)
def mayorante_raiz(resto, tramos, presupuesto):
    if tramos == 0:
        return Fraction(1)
    if resto%3 == 0:
        return Fraction(0)
    primero = 1 if resto%3 == 2 else 2
    modulo = 3**(tramos-1)
    padre = ((resto << primero)-1)//3
    peso = Fraction(9, 4**primero)
    total = Fraction(0)
    for extra in range(presupuesto+1):
        total += peso*mayorante_raiz(padre%modulo, tramos-1, presupuesto-extra)
        padre = 4*padre+1
        peso /= 16
    # En el resto de la progresión de exponentes la suma de los pesos es geométrica.
    return total + peso*Fraction(16, 15)*Fraction(12, 5)**(tramos-1)


def auditar(m, j, maximo, digitos, presupuesto):
    if m < 5 or j < 1:
        raise ValueError("Se requiere referencia ≥5 y plazo positivo.")
    sitios, pesos = [], []
    x, q = m, 0
    while x >= m:
        if len(sitios) >= maximo:
            raise ValueError(f"Descenso sin certificar en {maximo} pasos.")
        sitios.append(x)
        pesos.append(q)
        q += x%2
        x = paso(x)
    descenso = len(sitios)
    assert j < descenso and len(set(sitios)) == descenso
    assert all(3**s >= 2**k for k, s in enumerate(pesos))
    assert 3**q < 2**descenso
    # Las siguientes visitas posibles desde un sitio están en el orden del candidato.
    posteriores = set()
    while x not in (1, 2):
        if len(posteriores) >= maximo:
            raise ValueError(f"Cola sin certificar en {maximo} pasos.")
        assert x not in posteriores and x not in sitios
        posteriores.add(x)
        x = paso(x)
    assert 1 not in sitios and 2 not in sitios

    memoria = {1: None, 2: None}
    for k, y in enumerate(sitios[:j+1]):
        memoria[y] = k, 0, 0
    tope = max((y << k)//3**pesos[k] for k, y in enumerate(sitios[:j+1]))
    primera = j+1
    primera_fisica = j+1
    testigos = []
    for a in range(1, tope+1):
        datos = primera_entrada(a, memoria, maximo)
        if datos is None:
            continue
        k, reloj, impares = datos
        if a < m:
            primera_fisica = min(primera_fisica, k)
        alumno = 3**impares << k
        candidato = 3**pesos[k] << reloj
        if alumno < candidato or (alumno == candidato and a >= m):
            continue
        if k < primera:
            primera = k
            testigos.clear()
        if k == primera:
            testigos.append((a, reloj, impares))
    assert primera == j and any(a == m-4 for a, _, _ in testigos)
    assert (m-4, j, pesos[j]) in testigos
    for d in (1, 2, 3, 4):
        y, s = m-d, 0
        for k, (objetivo, w) in enumerate(zip(sitios, pesos)):
            assert ((y, s) == (objetivo, w)) == (d == 4 and k >= j)
            s += y%2
            y = paso(y)
    t = ((m+1) & -(m+1)).bit_length()-1
    u = (m+1) >> t
    assert t >= 3 and 3**t*u % 4 == 3
    sector = 3**(t-2)*u % 8
    y = sitios[j-1]
    p = Fraction(3**pesos[j-1], 2**(j-1))
    tramos = digitos+pesos[j-1]
    error = mayorante_raiz(y%3**tramos, tramos, presupuesto)/p**2
    minimo = max(0, floor((1-error)*10**6))
    print(f"m₀={m} t={t} sector={sector} origen máximo={tope} J={j} D={descenso} "
          f"peso={pesos[j]} objetivo={sitios[j]} testigos={len(testigos)} "
          f"menor testigo={testigos[0]} primera física={primera_fisica} "
          f"v={digitos} pares extra={presupuesto} supervivencia por millón≥{minimo}")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--casos", required=True, nargs="+", help="Pares referencia:fecha")
    p.add_argument("--tope-tramo", type=int, default=10000,
                   help="Máximo de pasos nuevos por origen antes de declarar el cotejo incompleto.")
    p.add_argument("--digitos-ternarios", type=int, required=True)
    p.add_argument("--pares-extra", type=int, required=True)
    args = p.parse_args()
    if args.digitos_ternarios < 1 or args.pares_extra < 0 or args.tope_tramo < 1:
        p.error("Se requiere v≥1, presupuesto≥0 y tope de pasos positivo.")
    for caso in args.casos:
        m, j = map(int, caso.split(":"))
        auditar(m, j, args.tope_tramo, args.digitos_ternarios, args.pares_extra)
