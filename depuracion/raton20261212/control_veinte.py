"""Contraste de las reducciones de altura, el mapa de P y sus plazos."""

import argparse
from fuego_once import cortos, FASES, perfil
from retirar_fases import avanzar, candidato, posicion

CICLOS = ((1,), (5, 7, 10), (17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34))
FORMAS = (4894, 16180, 628, 88)
FASES_P = FASES+(316, 472, 16)


def altura(w):
    return (w & -w).bit_length()-1


def par(x, e):
    return avanzar(x, e), avanzar(9*x+2, e)


def reducir16(x):
    inicial = altura(x+16)
    vueltas = 0
    while (x+16) % 2**55 == 0:
        y = 9*((x+16)//4)-16
        assert y % 15 == 11 and y % 27 != 2 and y > x
        assert par(x, 17) == par(y, 15)
        assert altura(y+16) == altura(x+16)-2
        x = y
        vueltas += 1
    assert vueltas == max(0, (inicial-53)//2)
    return vueltas


def entradas(a, h, copias):
    t = ((11+h)*pow(2, -a, 15)) % 15
    t += 15*(1-t % 2)
    for v in copias:
        x = ((t+30*v) << a)-h
        assert x > 0 and x % 15 == 11 and altura(x+h) == a
        yield x


def alturas(lista, copias):
    total = total16 = total316 = 0
    for a in lista:
        for u in entradas(a, 16, copias):
            total16 += reducir16(u)
        for x in entradas(a, 316, copias):
            if a >= 50:
                y, z = 3*((x+316) >> 7)-16, ((x+316) >> 1)-145
                assert y % 15 == z % 15 == 11 and 0 < y < z < x
                p, q = par(x, 50)
                r, s = par(y, 43)
                t, v = par(z, 49)
                assert p == r and s == t and q == v
            if a >= 78:
                # El tercer candidato se enlaza por seis primeros saltos.
                p = avanzar(x, 78)
                for k in range(7, 28, 4):
                    y = 3*((x+316) >> k)-16
                    assert 0 < y < x and y % 15 == 11
                    r, s = par(y, 78-k)
                    assert p == r
                    p = s
                assert p == avanzar(candidato(x, 3), 78)
            vueltas = 0
            while (x+316) % 2**75 == 0:
                w = x+316
                u, v = 27*(w >> 9)-16, 27*(w >> 13)-16
                y = 3**14*(w >> 22)-316
                assert 0 < v < u < x < y
                assert y % 15 == u % 15 == v % 15 == 11 and y % 27 != 2
                p, q = par(x, 61)
                r, s = par(u, 52)
                t, z = par(v, 48)
                f, g = par(y, 39)
                assert (p, s, z, q) == (r, t, f, g)
                assert altura(y+316) == altura(w)-22
                x = y
                vueltas += 1
            assert vueltas == max(0, (a-53)//22)
            total316 += vueltas
            total += 1
    print("Entradas por fase", total, "vueltas directas en −16 y −316", total16, total316)
    print("Posiciones para −16 ante 10, 136, 68, 34, 472, 316")
    print(*(posicion(16, h) for h in (10, 136, 68, 34, 472, 316)))
    print("Para −316 ante 16", posicion(316, 16))


def mapa(copias):
    print("b F p h q con salidas 3^p t−1 y 3^q t−h")
    minimos = {1: 32}
    for b, cantidad in zip(FORMAS, (1, 1, 3, 11)):
        for e in range(54, 54+cantidad):
            _, a, p, _ = perfil(b, 0, e)[e]
            _, h, q, _ = perfil(b, 1, e)[e]
            p, q = p+3, q+3
            assert a == 1 and h in FASES and p >= 32
            if h != 1:
                minimos[h] = q
            print(b, e, p, h, q)
            for v in copias:
                t = 1+v
                x = (27*t << e)-b
                assert x % 27 == 20 and x % 2 == 0
                assert par(x, e) == (3**p*t-1, 3**q*t-h)
    assert set(minimos) == set(FASES)
    pares = [h for h in FASES_P if h % 2 == 0]
    print("b y posiciones frente a", *pares)
    for b in FORMAS:
        fila = []
        for h in pares:
            j = 0
            for r in range(48):
                modulo = 2**(r+4)
                if (pow(9, j, modulo)*(4*b-1)-(4*h-1)) % modulo:
                    j += 2**r
            assert (pow(9, j, 2**51)*(4*b-1)-(4*h-1)) % 2**51 == 0
            assert (pow(9, j, 2**56)*(4*b-1)-(4*h-1)) % 2**56 != 0
            fila.append(j)
        print(b, *fila)
    print("h | a p b q al paso 68 | menor margen sobre su umbral al paso 194")
    for h in FASES_P:
        datos = [perfil(h, d, 194) for d in range(8)]
        for e, numeros in ((68, datos[:2]), (194, datos)):
            margen = min(f[e][2]-minimos[f[e][1]] for f in numeros)
            assert margen >= 0
            for v in copias:
                t = (20+h)*pow(2, -e, 27) % 27+27*(1+v)
                x = (t << e)-h
                assert x % 27 == 20
                for d, f in enumerate(numeros):
                    _, b, p, _ = f[e]
                    assert avanzar(candidato(x, d), e) == 3**p*t-b
        print(h, *datos[0][68][1:3], *datos[1][68][1:3], margen)


def bloques():
    assert 3**126 > 3*2**198
    assert 2**14*3**21 < 3**17*2**21
    for h in (7, 88):
        datos = [perfil(h, d, 198) for d in range(8)]
        extras = []
        for f in datos:
            assert f[132][1] == f[165][1] and f[132][1] in FASES
            extras.append(f[165][2]-f[132][2])
            assert extras[-1] >= 21
            assert all(3**4*f[i][3] > 2**i for i in range(132, 165))
        for j in range(1, 8):
            signo = extras[0]-extras[j]
            assert abs(signo) >= 1
            for i in range(132, 165):
                assert (datos[0][i][2]-datos[j][i][2])*signo > 0
        print("−"+str(h), "pesos al añadir 33", *extras)


def barrera88(corte):
    if corte < 177:
        raise ValueError("El control requiere el paso 176")
    for ciclo in CICLOS:
        assert tuple(-avanzar(-h, 1) for h in ciclo) == ciclo[1:]+ciclo[:1]
        assert 3**sum(h % 2 for h in ciclo) > 2**len(ciclo)
    datos = [perfil(88, d, corte) for d in range(8)]
    maximo = max(z for f in datos for _, z, _, _ in f)
    assert maximo < 3**21
    for f in datos:
        assert f[176][1] in FASES and f[corte][2] >= 21
        assert all(pot > 3**22*2**i for i, _, _, pot in f[corte:])
    total = 0
    for b in datos[1:]:
        assert datos[0][176][1:3] != b[176][1:3]
        for (i, z, _, f), (j, y, _, g) in cortos(datos[0][:corte], b[:corte]):
            total += 1
            if z == y or (z-y) % min(f, g):
                continue
            m = max(i, j)
            den = (f << (m-i))-(g << (m-j))
            if den and abs(den) <= abs(z-y):
                u, resto = divmod(z-y, den)
                assert resto or (u << m) <= 88, (i, j, u)
    print("−88, corte", corte, "máximo", maximo, "parejas", total, "excepciones", 0)


def main():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument("--alturas", nargs="+", type=int, required=True)
    lector.add_argument("--copias", nargs="+", type=int, required=True)
    lector.add_argument("--corte", type=int, required=True)
    p = lector.parse_args()
    if min(p.alturas) < 9 or min(p.copias) < 0:
        lector.error("Se requieren alturas de al menos 9 y copias naturales")
    alturas(p.alturas, p.copias)
    mapa(p.copias)
    bloques()
    barrera88(p.corte)


if __name__ == "__main__":
    main()
