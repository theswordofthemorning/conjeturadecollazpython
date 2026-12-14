"""Control entero de R², los Mersenne y la demora para todos los saltos."""

import argparse


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def prefijo(x, plazo):
    vistos = {x}
    for _ in range(plazo):
        x = paso(x)
        vistos.add(x)
    return vistos


def iterar(x, pasos):
    for _ in range(pasos):
        x = paso(x)
    return x


def rama(x, pasos):
    for _ in range(pasos):
        x = 9*x+2
    return x


def verificar_pares(n):
    y = rama(20, n)
    assert y == 81*rama(0, n)+20
    assert 4*y+1 == 3**(2*n+4)
    for b in (2*n+3, 2*n+4):
        cima = iterar(2**b-1, b)
        assert cima == 3**b-1
        assert iterar(cima, 2) == y
    return y


def sin_reunion(y, plazo):
    # T^j(R^d y) >= R^d(y)/2^plazo. Además T^i(y) <= 2^plazo y.
    # Cuando se rebasa el máximo del prefijo por ese factor ya no cabe ningún d.
    assert y > 0
    vistos = prefijo(y, plazo)
    limite = max(vistos) << plazo
    z = 9*y+2
    saltos = 0
    while z <= limite:
        assert not vistos.intersection(prefijo(z, plazo))
        saltos += 1
        z = 9*z+2
    assert 9**(saltos+1) * y <= z and z > limite
    return saltos


def prueba(x, inicio, plazo):
    assert inicio >= plazo+1
    periodo = 2**(plazo-1)
    h = 1 if x % 2 else 2
    residuo = rama(x, inicio) % 2**plazo
    sitios = []
    for l in range(periodo):
        if (residuo+h) % 2**plazo == 0:
            sitios.append(inicio+l)
        residuo = (9*residuo+2) % 2**plazo
    [lugar] = sitios
    y = rama(x, lugar)
    assert y >= 2**(2*plazo+1)
    assert (y+h) % 2**plazo == 0
    assert (y+h)//2**plazo > 2**plazo*h
    return lugar, sin_reunion(y, plazo)


def minimo_exacto(x, inicio, plazo):
    assert x % 2 == 0 and inicio >= plazo+4 and plazo >= 4
    modulo = 2**(plazo+2)
    residuo = rama(x, inicio) % modulo
    for l in range(inicio, inicio+2**(plazo+1)):
        t, r = divmod(residuo+2, 2**plazo)
        if r == 0 and (3**(plazo-2)*t) % 4 == 3:
            break
        residuo = (9*residuo+2) % modulo
    else:
        raise AssertionError("Falta la posición de demora exacta")
    y = rama(x, l)
    t, r = divmod(y+2, 2**plazo)
    assert r == 0 and t > 24*2**plazo and (3**(plazo-2)*t) % 4 == 3
    sin_reunion(y, plazo+1)
    assert iterar(y, plazo+2) == iterar(9*y+2, plazo+2)
    return l


def main():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument("--semillas", nargs="+", type=int, required=True)
    lector.add_argument("--plazos", nargs="+", type=int, required=True)
    lector.add_argument("--pares", type=int, required=True)
    opciones = lector.parse_args()
    if min(opciones.semillas) < 0 or min(opciones.plazos) < 1 or opciones.pares < 1:
        lector.error("Semillas naturales, plazos y número de pares positivos")
    for n in range(opciones.pares):
        verificar_pares(n)
    print("Pares de exponentes comprobados", opciones.pares,
          "desde B=3 hasta", 2*opciones.pares+2)
    assert iterar(1, 0) == iterar(3, 5) == iterar(20, 6) == 1
    for x in opciones.semillas:
        assert rama(x, 2) == 81*x+20
        assert rama(x, 2) % 27 == 20
        print("Semilla", x, "segunda imagen", rama(x, 2))
        for plazo in opciones.plazos:
            inicio = plazo+1
            lugar, saltos = prueba(x, inicio, plazo)
            repetido, _ = prueba(x, inicio+2**(plazo-1), plazo)
            assert repetido-lugar == 2**(plazo-1)
            print("  A", plazo, "índice", lugar, "siguiente", repetido,
                  "saltos examinados antes de la cota", saltos)
            if x % 2 == 0 and plazo >= 4:
                l = minimo_exacto(x, plazo+4, plazo)
                print("    índice", l, "mínimo exacto sobre todos los d", plazo+2)
    for plazo in opciones.plazos:
        for h in (1, 2):
            for t in (h*2**plazo+1, h*2**plazo+2):
                sin_reunion(2**plazo*t-h, plazo)
    print("Bordes de t y relojes desde cero incluidos")


if __name__ == "__main__":
    main()
