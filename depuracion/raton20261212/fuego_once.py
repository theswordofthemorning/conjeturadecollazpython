"""Relojes independientes de los siete saltos durante la imitación de ciclos."""

import argparse
from itertools import chain

CICLOS = ((1,), (5, 7, 10), (17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34))
FASES = tuple(chain.from_iterable(CICLOS))
PERIODO = {h: len(ciclo) for ciclo in CICLOS for h in ciclo}
EXCEPCIONES = {(37, 1): (8, 5, 34), (82, 1): (6, 3, 34)}
LIMITE = 3**21


def negativo(b):
    return (3*b-1)//2 if b % 2 else b//2


def perfil(h, d, tope):
    b = h
    for _ in range(d):
        b = 9*b-2
    p = 2*d
    datos = []
    for j in range(tope+11):
        datos.append((j, b, p, 3**p))
        p += b % 2
        b = negativo(b)
    return datos


def certificar(datos, tope):
    # Dentro de un ciclo, cada fase vuelve con cociente de pendientes > 1.
    assert datos[176][1] in FASES
    assert max(f[1] for f in datos) < LIMITE
    for j, b, _, potencia in datos[tope:]:
        assert b in FASES and potencia > 3**22 * 2**j
    assert datos[tope][2] >= 21


def cortos(a, b):
    # Toda pareja que tenga al menos una cuenta ajustada <21, una sola vez.
    fin_a = next(i for i, _, s, _ in a if s >= 21)
    fin_b = next(j for j, _, p, _ in b if p >= 21)
    for fila in a[:fin_a]:
        for otra in b:
            yield fila, otra
    for otra in b[:fin_b]:
        for fila in a[fin_a:]:
            yield fila, otra


def verificar(h, d, a, b, tope):
    # Una vez que ambos están en los ciclos, el mapa negativo es inyectivo allí.
    iguales = [(i, s, z) for (i, z, s, _), (_, y, p, _) in zip(a[:177], b[:177])
               if z == y and s == p]
    assert (iguales[0] if iguales else None) == EXCEPCIONES.get((h, d))
    total = posibles = candidatos = 0
    for (i, z, s, f), (j, y, p, g) in cortos(a[:tope], b[:tope]):
        total += 1
        delta = z-y
        if delta == 0 or delta % min(f, g):
            continue
        posibles += 1
        m = max(i, j)
        divisor = (f << (m-i)) - (g << (m-j))
        if not divisor or abs(divisor) > abs(delta):
            continue
        candidatos += 1
        t, resto = divmod(delta, divisor)
        if resto == 0 and t > 0 and (t << m) > h:
            raise AssertionError((h, d, i, j, t, (t << m)-h))
    return total, posibles, candidatos


def clasificar(tope):
    if tope < 177:
        raise ValueError("Se necesita la fase de entrada 176 y una vuelta completa")
    for ciclo in CICLOS:
        assert tuple(negativo(h) for h in ciclo) == ciclo[1:]+ciclo[:1]
        assert 3**sum(h%2 for h in ciclo) > 2**len(ciclo)
    assert len(PERIODO) == 15
    acumulado = [0, 0, 0]
    mayor = 0
    print("Corte", tope, "cota estricta de posiciones negativas", LIMITE)
    for h in FASES:
        a = perfil(h, 0, tope)
        certificar(a, tope)
        filas = []
        for d in range(1, 8):
            b = perfil(h, d, tope)
            certificar(b, tope)
            mayor = max(mayor, max(f[1] for f in b))
            datos = verificar(h, d, a, b, tope)
            acumulado = [u+v for u, v in zip(acumulado, datos)]
            filas.append(str(EXCEPCIONES.get((h, d), ("-",))[0]))
        print(f"{-h:4}", *filas)
    print("Máxima magnitud negativa", mayor)
    print("Parejas examinadas, pasan divisibilidad y pasan tamaño", *acumulado)
    print("Ninguna solución positiva con términos independientes distintos.")


# h, d, primer A, pares (pasos adicionales, primer z positivo).
SALIDAS = (
    (25, 4, 89, [(9, 141), (9, 507), (13, 2709), (11, 857), (8, 247), (8, 149),
                 (9, 369), (8, 269), (7, 119), (11, 1581), (7, 105)]),
    (55, 1, 22, [(7, 81), (7, 195), (10, 63), (9, 265), (6, 87), (9, 309),
                 (5, 51), (6, 47), (6, 29), (9, 397), (5, 57)]),
    (41, 2, 35, [(7, 57), (7, 159), (8, 295), (7, 147), (8, 119), (8, 73),
                 (11, 83), (8, 281), (8, 103), (6, 27), (6, 77)]),
    (61, 2, 38, [(8, 119), (8, 73), (11, 83), (8, 281), (8, 103), (6, 27),
                 (6, 77), (7, 57), (7, 159), (8, 295), (7, 147)]),
    (91, 2, 18, [(7, 81), (7, 195), (10, 63), (9, 265), (6, 87), (9, 309),
                 (5, 51), (6, 47), (6, 29), (9, 397), (5, 57)]),
    (136, 1, 55, [(10, 753), (9, 389), (11, 1145), (9, 51), (9, 175), (6, 69),
                  (7, 45), (7, 141), (8, 267), (9, 167), (6, 73)]),
    (68, 1, 54, [(10, 753), (9, 389), (11, 1145), (9, 51), (9, 175), (6, 69),
                 (7, 45), (7, 141), (8, 267), (9, 167), (6, 73)]),
    (34, 2, 53, [(10, 753), (9, 389), (11, 1145), (9, 51), (9, 175), (6, 69),
                 (7, 45), (7, 141), (8, 267), (9, 167), (6, 73)]),
    (1, 3, 17, [(18, 23913)]),
    (5, 6, 150, [(12, 3875), (12, 2461), (13, 7539)]),
    (10, 3, 29, [(6, 59), (8, 79), (6, 15)]),
    (17, 5, 71, [(7, 125), (9, 515), (10, 733), (10, 601), (9, 231),
                 (8, 29), (6, 57), (8, 77), (8, 263), (11, 195), (9, 65)]),
)


def ruta(x, pasos):
    # Implementación independiente, sirve también para enteros con signo.
    datos = [x]
    for _ in range(pasos):
        x = (x + (2*x+1)*(x & 1)) >> 1
        datos.append(x)
    return datos


def comprobar_mitad():
    mayor = 0
    for h in FASES:
        c = (11-h)//2 if h%2 else -(h+4)//2
        for j, inicio in enumerate([c, 9*c+2]):
            a = ruta(-h, 66)
            b = ruta(inicio, 65)
            assert b[-1] in (1, 2) or -b[-1] in FASES
            mayor = max(mayor, max(abs(n) for n in b))
            assert a[-1] != b[-1] or (sum(n%2 for n in a[:-1]) !=
                                      2*j+sum(n%2 for n in b[:-1]))
        assert (-h) % 8 != 2
    assert mayor+max(FASES) < 2**15
    print("Mitad del índice. Magnitud máxima de los dos centros", mayor)


def comprobar_siete():
    # Cambio en 33 pasos y cotas de pendientes para la fase -7.
    assert 3**(21*140) > 3**23*2**(33*140)
    assert 3**210 > 6*2**330
    print("Fase -7. Salto, incremento en 33 pasos y extremos del desfase inicial")
    a = perfil(7, 0, 198)
    for d in range(8):
        b = perfil(7, d, 198)
        sube = 22 if d == 0 else (33 if d == 2 else 21)
        diferencias = []
        for i in range(132, 165):
            _, y, p, g = b[i]
            assert b[i+33][1:3] == (y, p+sube) and g > 2**i
            diferencias.append(a[i][2]-p)
        if d == 2:
            assert max(diferencias) <= -1
        elif d:
            assert min(diferencias) >= 1
        print(d, sube, min(diferencias), max(diferencias))


def representante(h, A, residuo, modulo):
    # x=11 mod 15 y t en la clase binaria especificada.
    u = ((11+h)*pow(2, -A, 15)-residuo)*pow(modulo, -1, 15) % 15
    t = residuo+modulo*u
    x = (t << A)-h
    assert x > 0 and x % 15 == 11 and t % 2
    return x, t


def controles(vueltas):
    print("Salida. Fase, salto, A inicial, peso menor, margen, semilla")
    assert {h for h, _, _, _ in SALIDAS} == set(FASES)-{7, 37, 82}
    for h, d, inicio, datos in SALIDAS:
        p = PERIODO[h]
        assert len(datos) == p
        for i, (l, z) in enumerate(datos):
            for n in vueltas:
                A = inicio+i+p*n
                impar = ruta(-((9**d*(4*h-1)+1)//4), A)
                s = min(2*d+sum(x & 1 for x in impar[:-1]), sum(x & 1 for x in ruta(-h, A)[:-1]))
                modulo = 2**l
                residuo = z*pow(3, -s, modulo) % modulo
                x, t = representante(h, A, residuo, modulo)
                assert 3**s*t >= z
                origen = ruta(x, A+l)
                visita = ruta((9**d*(4*x+1)-1)//4, A+l)
                assert origen[-1] == visita[-1]
                assert set(origen[:A+1]).isdisjoint(visita[:A+1])
                if n == 0:
                    print(-h, d, A, s, l, z)
    for h in FASES:
        for d in range(8):
            trayectoria = ruta((9**d*(1-4*h)-1)//4, 187)
            for i, b, s, _ in perfil(h, d, 177):
                assert -trayectoria[i] == b
                assert s == 2*d + sum(x & 1 for x in trayectoria[:i])
        for n in vueltas:
            A = 8+n
            x, _ = representante(h, A, 1, 2)
            origen = ruta(x, A)
            for j in range(1, 8):
                otra = ruta((9**j*(4*x+1)-1)//4, A)
                comun = set(origen).intersection(otra)
                if (h, j) in EXCEPCIONES:
                    e = EXCEPCIONES[h, j][0]
                    assert origen[e] == otra[e]
                    assert set(origen[:e]).isdisjoint(otra[:e])
                else:
                    assert not comun
    print("Controles positivos y negativos correctos. Vueltas adicionales", *vueltas)


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--tope", type=int, required=True)
    opciones.add_argument("--vueltas", type=int, nargs="+", required=True)
    args = opciones.parse_args()
    if not __debug__ or min(args.vueltas) < 0:
        opciones.error("Activar las aserciones y usar vueltas no negativas")
    clasificar(args.tope)
    comprobar_siete()
    comprobar_mitad()
    controles(args.vueltas)
