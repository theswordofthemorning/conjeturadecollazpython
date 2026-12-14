"""Inventario sin restricción de familia. Atajo T en los positivos."""

import argparse
from fractions import Fraction
from cotejar_tres_unos import caminar, corte_posible, inversos, paso


Z = 1594318
LIMITE = 1572863
X0 = 786427


def por_descenso(tope):
    """Cada ruta sólo hasta su primer menor, que ya tiene su informe."""
    llegadas = {}
    largos = [0] * LIMITE
    maximo = 0
    for a in range(2, LIMITE):
        n = a
        impares = 0
        cortes = []
        for i in range(tope + 1):
            if n < a:
                break
            if n >= Z and corte_posible(n, Z):
                cortes.append((i, impares, n))
            impares += n % 2
            n = paso(n)
        else:
            raise ValueError(f"No se certificó el primer descenso de {a}")
        maximo = max(maximo, i)
        largos[a] = i + largos[n]
        if n in llegadas:
            cortes.extend((i + j, impares + s, b) for j, s, b in llegadas[n])
        if cortes:
            llegadas[a] = cortes
    return llegadas, maximo, max(largos)


def por_rachas(tope):
    """Segundo conteo. Agrupar divisiones, detener sólo en un sitio resuelto."""
    # Precomputar los intervalos que cortan [1,2^48) y comprobar ese techo.
    intervalos = set()
    base, ancho = Z + 1, 1
    while base - ancho < 2**48:
        intervalos.update(range(base - ancho, base))
        base *= 3
        ancho *= 2
    alcanzan = {}
    vistos = bytearray(LIMITE)
    vistos[1] = 1
    altura = 1
    for a in range(LIMITE - 1, 1, -1):
        if vistos[a]:
            continue
        n = a
        ruta = []
        cortes = []
        tiempo = peso = 0
        while n >= LIMITE or not vistos[n]:
            if tiempo > tope:
                raise ValueError(f"Tramo sin resolver desde {a}")
            if n < LIMITE:
                ruta.append((n, tiempo, peso))
            if n in intervalos:
                cortes.append((tiempo, peso, n))
            altura = max(altura, n)
            assert n < 2**48
            if n & 1:
                n = (3*n + 1) >> 1
                tiempo += 1
                peso += 1
            else:
                e = (n & -n).bit_length() - 1
                for j in range(1, e):
                    if n >> j in intervalos:
                        cortes.append((tiempo + j, peso, n >> j))
                n >>= e
                tiempo += e
        if n in alcanzan:
            cortes.extend((tiempo + j, peso + s, b) for j, s, b in alcanzan[n])
        for previo, i, r in ruta:
            vistos[previo] = 1
            if cortes:
                futuros = [(t-i, s-r, b) for t, s, b in cortes if t >= i]
                if futuros:
                    alcanzan[previo] = futuros
    assert all(vistos[1:])
    return alcanzan, altura


def familia(x):
    return {**{caminar(x, i)[0]: -i for i in (0, 1, 3, 4, 6, 7, 9, 12, 15)},
            2*x: 1, (4*x-1)//3: 2, 2*x+1: 1}


def verificar(tabla):
    assert set(tabla) == set(familia(X0)) and len(tabla) == 12
    print("a0  t  s  j-i  incremento relativo a x  a0 mod 8")
    for a, cortes in tabla.items():
        assert len(cortes) == 1
        t, s, b = cortes[0]
        assert b == Z and t-18 == familia(X0)[a]
        razon = Fraction(2**t * 9**6, 3**s * 8**6)
        assert 1 <= razon <= 2
        assert (razon == 1) == (a == X0)
        assert caminar(a, t) == (Z, s)
        print(a, t, s, t-18, razon, a % 8)
    for h, d in [(4, 5), (15, 5), (21, 11), (30, 15), (111, 70)]:
        divisor, modulo = 3**(d + 6), 2**max(0, h-18)
        u = divisor * (- (Z+1) * pow(9**6 * divisor, -1, modulo) % modulo)
        periodo = divisor * modulo
        u += max(0, (2**21 - u + periodo-1) // periodo) * periodo
        for q in (u, u + periodo):
            x = X0 + 8**6 * q
            assert (Z+1+9**6*q) % modulo == q % divisor == 0 and q >= 2**21
            assert x % 96 == 91
            trasladados = {a + (2**t * 9**6 * q)//3**s: t-18
                           for a, [(t, s, _)] in tabla.items()}
            assert trasladados == familia(x)
            predichos = {m: dif for m, dif in trasladados.items() if -dif <= h}
            assert min(predichos) == x and max(predichos) == 2*x+1
            if d <= 15:
                visitas = {(n, j-i) for i in range(h + 1)
                           for n, _, j in inversos(caminar(x, i)[0], 0, d)
                           if n <= 2*x+1}
                assert visitas == set(predichos.items())
        print(f"H={h} D={d} orígenes={len(predichos)}", "retroceso exhaustivo" if d <= 15 else "traslado")


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--tope", type=int, required=True)
    opciones = argumentos.parse_args()
    if not __debug__:
        raise ValueError("Se requieren las aserciones de Python")
    tabla, primero, largo = por_descenso(opciones.tope)
    otra, altura = por_rachas(opciones.tope)
    assert tabla == otra
    print(f"Desde 1 hasta {LIMITE-1}, mayor tiempo al primer menor para a>1: {primero}")
    print(f"Mayor tiempo hasta 1: {largo}. Máximo alcanzado: {altura}. Coinciden las dos listas.")
    verificar(tabla)


if __name__ == "__main__":
    ejecutar()
