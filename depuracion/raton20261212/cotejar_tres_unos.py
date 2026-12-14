"""Pruebas finitas de TRES_UNOS.md con el atajo T. Sin barridos al importar."""

import argparse
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import product


def paso(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2


def caminar(n, pasos):
    impares = 0
    for _ in range(pasos):
        impares += n % 2
        n = paso(n)
    return n, impares


def inversos(y, salto, plazo, j=0):
    """Todos los retrocesos comunes a y + salto*k, incluso para salto cero."""
    yield y, salto, j
    if j < plazo:
        yield from inversos(2 * y, 2 * salto, plazo, j + 1)
        if y % 3 == 2 and salto % 3 == 0:
            yield from inversos((2 * y - 1) // 3, 2 * salto // 3, plazo, j + 1)


def cubrir(x, a, y, b, i, h, d):
    """T^i(x+a*k) = y+b*k. La hoja da m=z+c*k con T^j(m)=y+b*k."""
    for z, c, j in inversos(y, b, d):
        if z % 8 == 7 and c % 8 == 0 and z <= 2 * x + 1 and c <= 2 * a:
            yield x, a, i, z, c, j, y, b
            return
    if i == h:
        raise ValueError(f"Sin certificado en {x} + {a}k")
    for inicial, sitio in ((x, y), (x + a, y + b)):
        yield from cubrir(inicial, 2 * a, paso(sitio), b * (1 + 2 * (sitio % 2)),
                          i + 1, h, d)


def verificar_hojas(h, d):
    hojas = [fila for x in range(3, 30) if x % 3
             for fila in cubrir(x, 27, x, 27, 0, h, d)]
    vistos = set()
    for x, a, i, z, c, j, y, b in sorted(hojas, key=lambda f: f[2]):
        assert a == 27 * 2**i and 3 <= x < a + 3 and x % 3
        assert not any((x % (27 * 2**k), k) in vistos for k in range(i + 1))
        vistos.add((x % a, i))
        assert 0 < z <= 2 * x + 1 and 0 < c <= 2 * a
        assert z % 8 == 7 and c % 8 == 0 and i <= h and j <= d
        # Verificación por la fórmula de avance, independiente del retroceso.
        assert c % 2**j == 0
        for origen, salto, reloj in ((x, a, i), (z, c, j)):
            fin, peso = caminar(origen, reloj)
            assert fin == y and salto * 3**peso == b * 2**reloj
            for k in (1, 2, 23):
                assert caminar(origen + k * salto, reloj) == (y + k * b, peso)
    assert sum(Fraction(27, a) for _, a, *_ in hojas) == 18
    assert caminar(7, 10)[0] == caminar(1, 1)[0] == 2
    print(f"Unidad x>=3, H={h}, D={d}. Hojas disjuntas={len(hojas)}. Masa=18/18.")
    print("Hojas por i:", sorted(Counter(f[2] for f in hojas).items()))
    print("Hojas por j:", sorted(Counter(f[5] for f in hojas).items()))
    print("x=1,2: m=7 alcanza 2 en diez pasos.")


def retroceso_directo(y, reloj):
    """Otra enumeración, por cada palabra inversa de longitud exacta."""
    for bits in product((0, 1), repeat=reloj):
        n = y
        for bit in bits:
            if bit and n % 3 != 2:
                break
            n = (2 * n - 1) // 3 if bit else 2 * n
        else:
            if n % 8 == 7:
                assert caminar(n, reloj)[0] == y
                yield n


def reloj_principal():
    x = 32601889
    assert x % 3
    minimos = []
    for i in range(22):
        y = caminar(x, i)[0]
        por_palabras = {n for j in range(12) for n in retroceso_directo(y, j)}
        assert por_palabras == {n for n, _, _ in inversos(y, 0, 11) if n % 8 == 7}
        if por_palabras:
            minimos.append((i, min(por_palabras)))
    assert min(m for i, m in minimos if i < 21) == 73354263 > 2 * x + 1
    assert minimos[-1] == (21, 214903)
    assert caminar(214903, 9)[0] == caminar(x, 21)[0] == 101996
    print(f"x={x}, techo={2*x+1}, D=11. Mínimos no vacíos (i,m):", minimos)


def reloj_visitante():
    # Racionales de denominador 23, numeradores enteros, paridad física.
    def distancias(y, j):
        if y % 8 == (7 * 23) % 8:
            yield j
        if j < 12:
            yield from distancias(2 * y, j + 1)
            if (2 * y - 23) % 3 == 0:
                yield from distancias((2 * y - 23) // 3, j + 1)

    ciclo = [5, 19, 40, 20, 10]
    dist = []
    for y, objetivo in zip(ciclo, ciclo[1:] + ciclo[:1]):
        assert ((3 * y + 23) // 2 if y % 2 else y // 2) == objetivo
        dist.append(min(distancias(y, 0)))
        # Representante positivo en el módulo suficiente para doce pasos.
        modulo = 8 * 3**12
        r = (y * pow(23, -1, modulo)) % modulo
        assert min(j for j in range(13) if list(retroceso_directo(r, j))) == dist[-1]
    assert dist == [12, 11, 11, 12, 11]
    print("Ciclo /23:", ciclo, "mínimos j:", dist)


def corte_posible(n, z):
    base, ancho = z + 1, 1
    while base - ancho <= n:
        if n < base:
            return True
        base *= 3
        ancho *= 2
    return False


def caja(tope):
    x0, z = 786427, 1594318
    assert caminar(x0, 18) == (z, 12)
    assert 2 * 8**6 < 9**6 and z > 2 * x0 + 1
    assert (2 * (x0 + 8**6 * 2**21) + 1) * (z + 1) < 1572863 * 9**6 * 2**21
    assert 2 * 8**6 * (z + 1) < 1572863 * 9**6
    limite = 2 * x0 + 1
    destinos = {1: False}
    alcanzados = set()
    ganadores = []
    for a in range(7, limite + 1, 8):
        ruta = []
        n = a
        while n not in destinos:
            if len(ruta) >= tope:
                raise ValueError(f"Ruta sin verificar desde {a}")
            ruta.append(n)
            n = paso(n)
        encontrado = destinos[n]
        for valor in reversed(ruta):
            if valor >= z and corte_posible(valor, z):
                alcanzados.add(valor)
                encontrado = True
            destinos[valor] = encontrado
        if encontrado:
            ganadores.append(a)
    assert ganadores == [limite] and alcanzados == {z}
    assert caminar(limite, 19) == (z, 12)
    print(f"Caja: {len(range(7, limite + 1, 8))} orígenes, {len(destinos)} "
          f"sitios hasta 1, máximo={max(destinos)}.")
    print("Cortes:", sorted(alcanzados), "orígenes:", ganadores)

    # Segunda pasada sin reutilizar caminos. Lista de intervalos por adelantado.
    alto = max(destinos)
    techos = [(z + 1) * 3**v for v in range(alto.bit_length())
              if (z + 1) * 3**v - 2**v <= alto]
    limite_inferior = [u - 2**v for v, u in enumerate(techos)]
    visitas = []
    mayor = 0
    for a in range(7, limite + 1, 8):
        n = a
        for t in range(tope + 1):
            if n == 1:
                mayor = max(mayor, t)
                break
            if n >= z:
                assert n <= alto
                v = bisect_right(limite_inferior, n) - 1
                if n < techos[v]:
                    visitas.append((a, t, v, n))
            n = (n + (2 * n + 1) * (n & 1)) >> 1
        else:
            raise ValueError(f"Segundo recorrido incompleto desde {a}")
    assert visitas == [(limite, 19, 0, z)]
    print(f"Sin memoria compartida, plazo máximo a 1={mayor}. (a,t,v,b):", visitas)


def casos_frontera():
    for h, d in ((4, 5), (18, 5), (21, 11), (53, 19), (96, 47)):
        k = max(0, h - 18)
        divisor = 3**(d + 6)
        u = -1594319 * pow(9**6, -1, 2**k) % 2**k
        u = divisor * (u * pow(divisor, -1, 2**k) % 2**k)
        u += ((2**21 - u + divisor * 2**k - 1) // (divisor * 2**k)) * divisor * 2**k
        x = 786427 + 8**6 * u
        y = 1594318 + 9**6 * u
        assert x % 3 and x % 16 == 11 and caminar(x, 18) == (y, 12)
        assert u >= 2**21 and u % divisor == 0 and (y + 1) % 2**k == 0
        assert caminar(x, 4)[0] == caminar(2 * x + 1, 5)[0]
        if d <= 11:
            lista = {(i, j, n) for i in range(h + 1)
                     for n, _, j in inversos(caminar(x, i)[0], 0, d)
                     if n % 8 == 7 and n <= 2 * x + 1}
            assert {n for _, _, n in lista} == {2 * x + 1}
            assert all(i + 1 == j for i, j, _ in lista)
        indice = (x - 11) // 16
        p = 27 * indice + 20
        assert caminar(x, 4)[0] == p == caminar(2*x+1, 5)[0]
        if d <= 11:
            for i in range(h - 4 + 1):
                for m, _, _ in inversos(caminar(p, i)[0], 0, d - 5):
                    assert m % 27 != 20 or m >= p
        print(f"Borde H={h} D={d} x={x} P={p}")


def familia_veinte(tope):
    x = 196607
    ruta = {}
    n = x
    for i in range(tope + 1):
        ruta[n] = i
        if n == 1:
            break
        n = paso(n)
    assert 1 in ruta and x % 27 == 20
    visitas = []
    for m in range(20, x, 27):
        y = m
        for j in range(tope + 1):
            if y in ruta:
                visitas.append((ruta[y], j, m, y))
                break
            y = paso(y)
        else:
            raise ValueError(f"Plazo insuficiente en P para {m}")
    visitas.sort()
    assert len(visitas) == 7281
    assert visitas[:2] == [(105, 3, 44381, 16643), (105, 14, 124679, 16643)]
    assert visitas[2][0] > 105 and (131, 92, 98300, 44) in visitas
    assert paso(131071) == x and 131071 % 8 == 7
    print("Tres unos, T(131071)=196607.")
    print("P, 7281 orígenes menores. Primeros (i,j,m,y):", visitas[:2])
    for i, j, m, y in [*visitas[:2], (131, 92, 98300, 44)]:
        s, r = caminar(x, i)[1], caminar(m, j)[1]
        assert s >= r
        a, c = 27 * 2**i, 27 * 2**j * 3**(s - r)
        assert c < a
        for k in (0, 1, 2, 101):
            assert caminar(x + a * k, i)[0] == caminar(m + c * k, j)[0] == y + 27 * 3**s * k
        print(f"m={m} pesos {s},{r}, razón de incrementos {Fraction(c,a)}")


def mixta():
    def base(n):
        return n % 3 != 2 and ((n % 8 == 7 and n % 32 != 23) or n % 16 == 11)

    clases = [n for n in range(96) if base(n)]
    assert clases == [7, 15, 27, 31, 39, 43, 63, 75, 79, 91]
    print("Base mixta módulo 96:", clases)


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--tope", required=True, type=int, help="pasos hasta 1 o encuentro")
    argumentos.add_argument("--omitir-caja", action="store_true", help="solo controles rápidos")
    opciones = argumentos.parse_args()
    if not __debug__:
        raise ValueError("Se requieren las aserciones de Python")
    verificar_hojas(21, 11)
    reloj_principal()
    reloj_visitante()
    casos_frontera()
    familia_veinte(opciones.tope)
    mixta()
    if not opciones.omitir_caja:
        caja(opciones.tope)


if __name__ == "__main__":
    ejecutar()
