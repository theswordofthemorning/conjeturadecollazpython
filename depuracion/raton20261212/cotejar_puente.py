"""Comparación en la salida de los tres ciclos. Sólo usa enteros."""

import argparse
from collections import Counter
from fractions import Fraction
from math import comb

# Magnitudes de las referencias al empezar cada paso del atajo.
CICLOS = {
    1: (1,),
    5: (5, 7, 10),
    17: (17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34),
}


def atajo(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def recorrer(n, pasos):
    impares = 0
    for _ in range(pasos):
        impares += n % 2
        n = atajo(n)
    return n, impares


def fase(g, a, conservar):
    ciclo = CICLOS[g]
    vueltas, j = divmod(a, len(ciclo))
    pares = vueltas * sum(v % 2 == 0 for v in ciclo)
    pares += sum(v % 2 == 0 for v in ciclo[:j])
    if conservar:
        d = 3 if g == 1 else pares + pares % 2
    else:
        d = 1 if g == 1 else pares
    delta = d - pares
    return a - d, delta, 3 ** delta - ciclo[j]


def origenes(g, a, q, conservar):
    n = 2 ** a * q - g
    u, delta, c = fase(g, a, conservar)
    if conservar:
        m = (n - 7) // 2 if g == 1 else 36 * 2 ** u * q - 16
        reloj = u + 2
    else:
        m, reloj = 2 ** u * q - 1, u
    x = 3 ** u * q - 1
    y = 3 ** delta * x + c
    assert 0 < m < n
    if conservar and n % 27 == 20:
        assert m % 27 == 20 and 16 * m < 9 * n
    assert recorrer(m, reloj)[0] == x
    assert recorrer(n, a) == (y, u + delta)
    return n, m, x, y


def avanzar_estado(nivel, suma, bit):
    # La segunda entrada es 3^nivel x + suma. Si el nivel cambia de
    # signo, se invierte la orientación para trabajar siempre con enteros.
    otro = (bit + suma) % 2
    nuevo = nivel + otro - bit
    if nuevo < 0:
        return 1, (1 - 3 * suma) // 2
    return nuevo, (3 ** otro * suma + otro - 3 ** nuevo * bit) // 2


def contar(estado, plazo):
    # x es par. Cada paso posterior abre exactamente dos extensiones.
    vivos = Counter({estado: 1})
    exitos = []
    for k in range(1, plazo + 1):
        cola = Counter()
        for (nivel, suma), cantidad in vivos.items():
            for bit in ((0,) if k == 1 else (0, 1)):
                cola[avanzar_estado(nivel, suma, bit)] += cantidad
        cola.pop((0, 0), None)
        vivos = cola
        fallos = sum(vivos.values())
        assert 2 * fallos >= comb(k, k // 2)
        exitos.append(2 ** (k - 1) - fallos)
    return exitos


def directo(estado, plazo):
    # Implementación independiente. Se escogen representantes positivos
    # de todas las clases de x par, y se comparan extremos y pesos.
    delta, c = estado
    aciertos = 0
    for i in range(2 ** (plazo - 1)):
        x = 256 + 2 * i
        y = 3 ** delta * x + c
        z, s = recorrer(x, plazo)
        w, t = recorrer(y, plazo)
        aciertos += (z == w and s == t + delta)
    return aciertos


def hasta_uno(x):
    vistos = {}
    impares = 0
    for paso in range(1000):
        assert x not in vistos
        vistos[x] = paso, impares
        if x == 1:
            return vistos, 2 * impares - paso
        impares += x % 2
        x = atajo(x)
    raise AssertionError("Se superó el plazo del ejemplo")


def exponente_dos(x, objetivo, trits):
    # Levantar un exponente por una cifra ternaria. Nunca construir 2^j.
    j, periodo, modulo = 0, 1, 1
    for nivel in range(1, trits + 1):
        modulo *= 3
        opciones = [j + periodo * i for i in range(2 if nivel == 1 else 3)]
        buenos = [i for i in opciones if pow(2, i, modulo)*x % modulo == objetivo % modulo]
        assert len(buenos) == 1
        j = buenos[0]
        periodo *= len(opciones)
    return j


def comprobar_cobertura():
    # Reconstrucción de los quince restos, con el primer representante de cada clase.
    residuos = set()
    cantidad = 0
    for g, ciclo in CICLOS.items():
        h = ciclo[16 % len(ciclo)]
        p = recorrer(-g, 16)[1]
        for rho in (0, 1, 3, 6, 7):
            r = next(i for i in range(1, 10) if (65536*i-g) % 9 == rho)
            residuos.add(65536*r-g)
            for t in (0, 1, 2, 2**35):
                n = 65536*(9*t+r)-g
                assert recorrer(n, 16) == (3**p*(9*t+r)-h, p)
                a = ((n+g) & -(n+g)).bit_length()-1
                pasos = {1: a+2, 5: 16, 17: 17}[g]
                assert recorrer(n, pasos)[0] % 27 == 20
            for x in [1, 2, 5, 7, 19, 20, 47, 2**80]:
                j = exponente_dos(x, 3**p*r-h, p+2)
                assert 0 <= j < 2*3**(p+1)
                # (2^j*x+h)/3^p módulo 9 a partir del numerador reducido.
                residuo = (pow(2, j, 3**(p+2))*x+h) % 3**(p+2)
                assert residuo == 3**p*(r % 9)
                cantidad += 1
    assert len(residuos) == 15
    print("Restos abiertos:", sorted(residuos))
    print("Levantamientos modulares comprobados:", cantidad)


def ejemplos():
    for g, q, iguales in [(1, 3, False), (5, 19, False), (17, 13, False),
                          (1, 273, True), (5, 181, True), (17, 499, True)]:
        a = 16
        n, m, x, y = origenes(g, a, q, True)
        u, delta, _ = fase(g, a, True)
        assert n % 27 == m % 27 == 20
        tx, dx = hasta_uno(x)
        ty, dy = hasta_uno(y)
        z = next(v for v in ty if v in tx)
        i, j = a + ty[z][0], u + 2 + tx[z][0]
        assert recorrer(n, i)[0] == recorrer(m, j)[0] == z
        assert (dx - dy == 2 * delta) == iguales
        if iguales:
            assert tx[z][0] == ty[z][0] and tx[z][1] == ty[z][1] + delta
        print("n, m, T^i(n)=T^j(m), i, j, D(x)-D(y), 2δ:",
              n, m, z, i, j, dx - dy, 2 * delta)


def comprobar(plazo, contraste, longitudes):
    comprobar_cobertura()
    pruebas = 0
    for g, ciclo in CICLOS.items():
        assert tuple(-atajo(-v) for v in ciclo) == ciclo[1:] + ciclo[:1]
        for a in range(16, 16 + longitudes):
            for q in range(1, 55, 2):
                for conservar in [False, True]:
                    origenes(g, a, q, conservar)
                    pruebas += 1
    print("Pares de orígenes con q impar de 1 a 53:", pruebas)
    for conservar in [False, True]:
        print("Destino del menor:", "familia P" if conservar else "libre")
        comprobar_fases(plazo, contraste, conservar)
    for estado in [(0, 7), (0, 10)]:
        # En la distancia 10 el menor recorre ambas paridades.
        # Aquí sólo se contrasta el motor para el caso par.
        assert directo(estado, contraste) == contar(estado, contraste)[-1]
    ejemplos()


def comprobar_fases(plazo, contraste, conservar):
    resultados = {}
    for g, periodo in [(1, 1), (5, 6 if conservar else 3), (17, 11)]:
        fraccion = Fraction(0)
        for a in range(16, 16 + periodo):
            _, delta, c = fase(g, a, conservar)
            estado = delta, c
            assert fase(g, a + periodo, conservar)[1:] == estado and estado not in resultados
            cuenta = contar(estado, plazo)
            for k in range(1, contraste + 1):
                assert directo(estado, k) == cuenta[k - 1]
            resultados[estado] = cuenta
            fraccion += Fraction(cuenta[-1], 2 ** (plazo + a - 16))
            primero = next((j for j, v in enumerate(cuenta, 1) if v), None)
            print("g, a, δ, c, primer éxito, éxitos al plazo:", g, a, delta, c,
                  primero, cuenta[-1])
        fraccion /= 1 - Fraction(1, 2 ** periodo)
        print("Fracción para g =", g, "con a ≥ 16:", fraccion)
    assert len(resultados) == (18 if conservar else 15)
    print("Denominador al plazo:", 2 ** (plazo - 1))


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--plazo", type=int, required=True)
    opciones.add_argument("--contraste", type=int, required=True)
    opciones.add_argument("--longitudes", type=int, required=True)
    args = opciones.parse_args()
    if not (1 <= args.contraste <= args.plazo and args.longitudes >= 1):
        opciones.error("Se requiere 1 ≤ contraste ≤ plazo y longitudes ≥ 1.")
    comprobar(args.plazo, args.contraste, args.longitudes)
