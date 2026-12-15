"""Tritonas. Adelantos a plazo fijo y menores en empates de pesos iguales."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction

from control_descenso_marcas import comienzo, exceso, sobrevivientes
from control_treinta import clases, minimo


def pareja(r, h):
    a, b, p, q = r, 3*r+2, 0, 1
    for _ in range(h):
        i, j = a % 2, b % 2
        a, b = ((1+2*i)*a+i)//2, ((1+2*j)*b+j)//2
        p, q = p+i, q+j
    return a, b, p, q


def recta(a, b, p, q):
    return q-p, 3**max(0, p-q)*b-3**max(0, q-p)*a


def agregar(destinos, j):
    # z≡2 (mod 3). Se permiten los dos órdenes y cualquier paridad.
    for z in range(2, 3 << j, 3):
        a, b, p, q = pareja(z, j)
        destinos[recta(a, b, p, q)].append((a, p))
        destinos[recta(b, a, q, p)].append((b, q))


def cubre(fila, destinos):
    a, _, p, _ = fila
    restos = set()
    for c, s in destinos.get(recta(*fila), ()):
        divisor = 3**(min(s, p)+1)
        if (c-a) % divisor:
            continue
        if s <= p:
            return Fraction(1)
        m = 3**(s-p)
        restos.add((m, ((c-a)//divisor) % m))
    # Dos clases ternarias que se tocan están anidadas.
    elegidos = []
    for m, i in sorted(restos):
        if not any(i % b == u for b, u in elegidos):
            elegidos.append((m, i))
    return sum((Fraction(1, m) for m, _ in elegidos), Fraction(0))


def paso(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


def recorrer(x, j):
    for _ in range(j):
        x = paso(x)
    return x


def inversa(x, h):
    # Contraste físico sin rectas, residuos calculados ni pesos de destino.
    a, b = recorrer(x, h), recorrer(3*x+2, h)
    if min(a, b) <= 2:
        return False
    for w, v in ((a, b), (b, a)):
        candidatos = [w]
        for j in range(h):
            siguientes = []
            for z in candidatos:
                if z % 3 == 2:
                    if recorrer(3*z+2, j) == v:
                        return True
                    siguientes.append((2*z-1)//3)
                siguientes.append(2*z)
            candidatos = siguientes
    return False


def verificar(hasta, contraste):
    destinos = defaultdict(list)
    agregar(destinos, 0)
    vivos = [8]
    print('H, densidad de Corto, firmas distintas, total, fuera de Corto y primera del bloque')
    for h in range(2, hasta+1):
        agregar(destinos, h-1)
        if h > 2:
            vivos = vivos+[r+(3 << (h-1)) for r in vivos]
        anteriores = {pareja(r, h): r for r in reversed(vivos)}
        vistos = {}
        cubiertos, quedan = Fraction(0), Fraction(0)
        choques = []
        for r in range(8, 3 << h, 12):
            fila = pareja(r, h)
            f = cubre(fila, destinos)
            assert 0 <= f <= 1
            cubiertos += f
            if h <= contraste:
                periodo = 3**max(0, h-max(fila[2:]))
                base = 3**(4*h+4)
                n = sum(inversa(r+(3 << h)*(base+i), h) for i in range(periodo))
                assert f == Fraction(n, periodo), (h, r, f, n, periodo)
            if fila not in vistos:
                vistos[fila] = r
                quedan += 1-f
            elif h <= 14:
                choques.append((r, vistos[fila]))
        assert anteriores == vistos
        vivos = list(vistos.values())
        if h < 14:
            assert not choques
        if h == 14:
            assert choques == [(r, r-12) for r in (7700, 10292, 28916, 43412)]
            print('Primeros empates', *choques)
        total = 1 << (h-2)
        print(h, cubiertos/total, len(vivos), total, quedan/total)
        if h == 12:
            assert cubiertos/total == Fraction(3785, 9216)
        if h == 17:
            assert cubiertos/total == Fraction(533515, 884736)
        assert len(vivos) <= 2**27*(h-1)*Fraction(1954, 1000)**(h-2)


def constantes():
    # Umbral 609/1000, cola binomial por inclinación y cota de la recurrencia.
    assert 3**609*1000**1000 < 1954**1000
    assert 1000**2000 < 1954**1000*609**609*391**391
    assert 2*977**30 < 1000**30
    rho, tasa = Fraction(966, 1000), Fraction(977, 1000)
    assert 4*rho**2 > 2 and (4*rho**2-2)**2 > 3
    assert Fraction(2, 512)/(1-rho/tasa) < Fraction(1, 2)
    assert 108*(2*512**2+1)+2 < 2**26
    print('Constantes de la cota sublineal verificadas')
    filas = clases(12)
    base = Fraction(845, 1024)*Fraction(19, 54)
    distancia = minimo(filas)/108
    assert distancia == Fraction(4802881517, 128536820158464)
    print('Sin las treinta filas, límite y ahorro', base, distancia)
    for d, estados in sobrevivientes(comienzo(filas), 256):
        if d in (12, 16, 64, 256):
            print('Plazo exterior', d, base+exceso(estados, d))


if __name__ == '__main__':
    opciones = ArgumentParser()
    opciones.add_argument('--hasta', type=int, required=True)
    opciones.add_argument('--contraste', type=int, required=True)
    args = opciones.parse_args()
    if not 2 <= args.contraste <= args.hasta:
        opciones.error('Se requiere 2 ≤ contraste ≤ hasta')
    verificar(args.hasta, args.contraste)
    constantes()
