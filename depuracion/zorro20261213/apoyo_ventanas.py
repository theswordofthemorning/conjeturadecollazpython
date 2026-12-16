"""Decisión de apoyo por huellas con plazos de origen y visitante independientes."""
import argparse
from collections import Counter
from itertools import chain

from contraste_huellas import ampliar, prefijo
from retorno_ventanas import posibles
from ventanas_huella import franjas, semillas, superior, unir


def interseccion(z, s, menor):
    # Recorre cada valor de la cadena a lo sumo una vez, incluidos los múltiplos de 3.
    cola = [z]
    vistos = set()
    while cola:
        a = cola.pop()
        if a < menor or a in vistos:
            continue
        if a in s:
            return True
        vistos.add(a)
        if a > 1 and (not a % 2 or not superior(a)):
            cola.append(a//2)
        if a > 1 and a % 4 == 1:
            cola.append((3*a+1)//4)
        if a % 3 == 2:
            cola.append((2*a-1)//3)
    return False


def intervalos(k, J, s):
    # Se llama sólo con k>=3 y a partir del piso b>=3k para todo objetivo b.
    base = (min(s)-1)*2**J
    y = 81*k-61
    m0 = max(1, (base-1)//3**J)
    if m0 > y:
        return
    if m0 < J:
        yield m0, min(y, J-1)
    if J > y:
        return
    L = 0
    while base*4**(L+1) <= (y+1)*3**(J+L+1):
        L += 1
    inicio = max(J, m0)
    grupos = (unir(franjas(e, J, L, inicio, y, s)) for e in range(-L, J+L+1))
    yield from unir(chain.from_iterable(grupos))


def origen(k, m, resto, cuenta):
    if resto >= 5 and 32*m < 9*k+2:
        cuenta["cinco"] += 1
        return True
    for j, p, lado, l, a, ajustada in posibles(k, m, resto):
        if not ajustada:
            continue
        cuenta["ensayos"] += 1
        z = a
        for _ in range(j):
            z = (3*z+1)//2 if z % 2 else z//2
        if z == m:
            return True
    return False


def literal(k, objetivo, J):
    for l in range(k):
        for a in (9*l+2, 81*l+20):
            if not objetivo.isdisjoint(ampliar(prefijo(a, J))):
                return True
    return False


def resolver(k, objetivo, J, cuenta):
    """Objetivo es la unión de una o ambas huellas completas del índice k."""
    if k < 3:
        cuenta["directos"] += 1
        return literal(k, objetivo, J)
    if min(objetivo) < 3*k:
        cuenta["piso"] += 1
        return True
    s = semillas(objetivo)
    menor = min(s)
    piso = [menor]
    for _ in range(J):
        piso.append(2*piso[-1]//3)
    for bajo, alto in intervalos(k, J, s):
        for m in range(bajo, alto+1):
            if not m % 3:
                continue
            cuenta["minimos"] += 1
            if m < J:
                cuenta["pequenos"] += 1
            z = m
            for i in range(J+1):
                if z < m or z < piso[J-i]:
                    break
                if z >= menor and interseccion(z, s, menor):
                    cuenta["retenidos"] += 1
                    if origen(k, m, J-i, cuenta):
                        return True
                    break
                z = (3*z+1)//2 if z % 2 else z//2
    return False


def apoyo(k, H, J, lado, cuenta):
    if min(k, H, J) < 0 or lado not in ("x", "y", "ambos"):
        raise ValueError("Parámetros fuera de dominio")
    puntos = set()
    if lado != "y":
        puntos.update(prefijo(9*k+2, H))
    if lado != "x":
        puntos.update(prefijo(81*k+20, H))
    return resolver(k, ampliar(puntos), J, cuenta)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("indice", type=int)
    parser.add_argument("objetivo", type=int)
    parser.add_argument("visitante", type=int)
    parser.add_argument("lado", choices=["x", "y", "ambos"],
                        help="ambos consulta si al menos uno tiene apoyo")
    args = parser.parse_args()
    cuenta = Counter()
    print(apoyo(args.indice, args.objetivo, args.visitante, args.lado, cuenta), dict(cuenta))
