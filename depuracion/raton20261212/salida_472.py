"""Traslados de −472 y control finito del prefijo de −316."""

import argparse
from fuego_once import CICLOS, FASES, cortos, negativo, perfil
from retirar_fases import avanzar, candidato, posicion


def traslados(alturas, copias):
    cantidad = reducciones = 0
    for a in alturas:
        if a < 53:
            raise ValueError("La retirada está demostrada desde la altura 53")
        t = (3*pow(2, -a, 15)) % 15
        t += 15*(1-t % 2)
        for v in copias:
            x = ((t+30*v) << a)-472
            y = 108*(x+472)-22528
            assert x % 15 == y % 15 == 11 and x < y and y % 27 != 2
            assert avanzar(x, 53) == avanzar(y, 55)
            assert avanzar(candidato(x, 1), 53) == avanzar(candidato(y, 1), 55)
            cantidad += 1
            if (x+472) % 27 == 0:
                z = 2*((x+472)//3)-316
                assert 0 < z < x and z % 15 == 11 and z % 27 != 2
                assert avanzar(x, 53) == avanzar(z, 54)
                assert avanzar(candidato(x, 2), 53) == avanzar(candidato(z, 1), 54)
                reducciones += 1
    print("Traslados al mayor", cantidad, "con reducción al menor", reducciones)
    print("b | posiciones en orden 10, 136, 68, 34, 472")
    for b in (316, 22528):
        print(b, "|", *(posicion(b, h) for h in (10, 136, 68, 34, 472)))


def revisar(datos, corte):
    assert datos[194][1] in FASES
    assert max(f[1] for f in datos) < 3**21
    assert datos[corte][2] >= 21
    for i, h, _, potencia in datos[corte:]:
        assert h in FASES and potencia > 3**22*2**i


def barrera(corte):
    if corte < 195:
        raise ValueError("El corte debe incluir el paso 194")
    for ciclo in CICLOS:
        assert tuple(negativo(h) for h in ciclo) == ciclo[1:]+ciclo[:1]
        assert 3**sum(h % 2 for h in ciclo) > 2**len(ciclo)
    a = perfil(316, 0, corte)
    revisar(a, corte)
    total = 0
    maximo = max(f[1] for f in a)
    entradas = []
    for d in range(1, 8):
        b = perfil(316, d, corte)
        revisar(b, corte)
        maximo = max(maximo, max(f[1] for f in b))
        entradas.append(next(i for i, h, _, _ in b if h in FASES))
        assert a[194][1:3] != b[194][1:3]
        for (i, z, _, f), (j, y, _, g) in cortos(a[:corte], b[:corte]):
            total += 1
            if z == y or (z-y) % min(f, g):
                continue
            m = max(i, j)
            den = (f << (m-i))-(g << (m-j))
            if den == 0 or abs(den) > abs(z-y):
                continue
            u, resto = divmod(z-y, den)
            assert resto or (u << m) <= 316, (d, i, j, u)
    print("−316, entrada en ciclo por candidato", *entradas)
    print("Corte", corte, "máxima magnitud", maximo, "parejas", total, "excepciones", 0)


def main():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument("--alturas", nargs="+", type=int, required=True)
    lector.add_argument("--copias", nargs="+", type=int, required=True)
    lector.add_argument("--corte", type=int, required=True)
    datos = lector.parse_args()
    if min(datos.copias) < 0:
        lector.error("Las copias deben ser naturales")
    traslados(datos.alturas, datos.copias)
    barrera(datos.corte)


if __name__ == "__main__":
    main()
