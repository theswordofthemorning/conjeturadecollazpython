"""Obtiene el destino con una congruencia y rehace la ruta directa."""
import argparse
from hashlib import sha256


def construir(k):
    potencia = 1
    correccion = 0
    escala = 0
    for _ in range(k):
        nuevo = (3 * potencia).bit_length()
        correccion = (correccion << (nuevo - escala)) + potencia
        potencia *= 3
        escala = nuevo
    a = correccion * pow(2**escala, -1, potencia) % potencia
    a += (2 * k + 1 - a % 2) * potencia
    assert a % 2 and 2 * k * potencia < a < 2 * (k + 1) * potencia
    x, r = divmod((a << escala) - correccion, potencia)
    assert r == 0
    return a, x


def revisar(k, a, x):
    ruta = []
    saltos = []
    for _ in range(k):
        assert x % 2 and a < x < 2 * a
        ruta.append(x)
        y = 3 * x + 1
        v = 0
        while y % 2 == 0:
            v += 1
            y //= 2
        assert 1 <= v <= 2
        saltos.append(v)
        x = y
    assert x == a and len(set(ruta)) == k
    unos = 0
    for i, h in enumerate(reversed(saltos), 1):
        unos += h == 1
        z = 3**i << unos
        assert z < 4**i < z * 2
    return ruta, unos


def digito_a_digito(k):
    a = 1
    x = 1
    u = 1
    v = 1
    for _ in range(k):
        h = 2 if 2 * u < 3 * v else 1
        cifras = [i for i in range(3) if ((x + 2 * u * i) << h) % 3 == 1]
        assert len(cifras) == 1
        c = cifras[0]
        a += 2 * v * c
        x = (((x + 2 * u * c) << h) - 1) // 3
        u <<= h
        v *= 3
    return a + 2 * k * v, x + 2 * k * u


def comprobar(largos):
    print("k,bits_destino,unos,huella_ruta")
    for k in largos:
        a, x = construir(k)
        assert (a, x) == digito_a_digito(k)
        ruta, unos = revisar(k, a, x)
        huella = sha256()
        for y in ruta + [a]:
            huella.update((hex(y) + "\n").encode("ascii"))
        print(k, a.bit_length(), unos, huella.hexdigest(), sep=",")


if __name__ == "__main__":
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--longitudes", type=int, nargs="+", required=True)
    opciones = argumentos.parse_args()
    if min(opciones.longitudes) < 0:
        argumentos.error("La longitud debe ser no negativa")
    comprobar(opciones.longitudes)
