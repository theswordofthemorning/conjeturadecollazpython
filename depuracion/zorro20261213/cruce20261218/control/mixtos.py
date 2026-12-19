"""Construcción y contraste por trayectoria del prefijo de módulo arbitrario.

Se decide primero la columna módulo m y se ajusta luego una marca a la vez,
desde la última hacia la primera. Para recorrer T se saltan las rachas de
ceros tras comprobar la paridad de todo el bloque con la valoración binaria.
"""
from argparse import ArgumentParser
from csv import writer
from math import gcd, lcm
from pathlib import Path


def quitar(n, p):
    assert n > 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k, n


def pasos(n, j):
    peso = 0
    for _ in range(j):
        peso += n % 2
        n = n//2 if n % 2 == 0 else (3*n+1)//2
    return n, peso


def verificar(n, d, posiciones, objetivo):
    # Recorrido directo sin usar el numerador afín ni sus congruencias.
    fecha = 0
    for p in posiciones:
        assert fecha <= p < d
        ceros = (n & -n).bit_length()-1
        assert ceros == p-fecha
        n = (3*(n >> ceros)+1)//2
        fecha = p+1
    assert n == objetivo << (d-fecha)


class Prefijo:
    def __init__(self, modulo):
        self.modulo = modulo
        self.j, impar = quitar(modulo, 2)
        self.a, self.m = quitar(impar, 3)
        self.d = 12*modulo**2
        p = self.a+self.j
        phi = sum(gcd(x, self.m) == 1 for x in range(self.m))
        h, _ = quitar(phi, 3)
        q = p+h+1
        self.r = q+self.m-1
        bloque = 6*3**p*phi
        giro = lcm(phi, 2*3**(q-1))
        base = 3**q
        assert self.r*bloque+2*base//3 <= self.d and self.r <= 2*modulo
        assert 3*giro <= bloque and giro % 2 == 0
        assert pow(2, giro, base) == 1 and pow(2, giro, 3*base) != 1
        semilla = (base-1)//2
        self.base = base
        self.giro = giro
        self.giros = {semilla*pow(2, i, base) % base: i for i in range(2*base//3)}
        assert len(self.giros) == 2*base//3
        cubiertos = {semilla % self.m: 0}
        for i in range(q, self.r):
            nuevas = {}
            for y, codigo in cubiertos.items():
                for b in (0, 1):
                    nuevas[(y+(3**i << b)) % self.m] = codigo + (b << i)
            assert len(nuevas) >= min(len(cubiertos)+1, self.m)
            cubiertos = nuevas
        assert len(cubiertos) == self.m
        self.codigo = cubiertos
        self.puestos = [(self.r-i-1)*bloque for i in range(self.r)]
        self.precision = base*3**self.r

    def elegir(self, destino, resto):
        assert destino > 0 and destino % 3 and 0 <= resto < (1 << (7*self.modulo**2))
        c, w = pasos(resto, self.j)
        total = destino << self.d
        valor = total-3**self.r*c
        origen = self.giros[valor % self.base]
        lateral = valor*pow(2, -origen, self.m) % self.m
        codigo = self.codigo[lateral]
        posiciones = [p+origen+((codigo >> i) & 1) for i, p in enumerate(self.puestos)]
        # Corrección triangular de los dígitos ternarios. Los cambios
        # en cada marca dejan todo lo anterior y el resto lateral fijos.
        potencia = self.precision
        actual = sum(pow(3, i, potencia)*pow(2, p, potencia)
                     for i, p in enumerate(posiciones)) % potencia
        error = (valor-actual) % potencia
        fijo = self.base
        for i, puesto in enumerate(posiciones):
            assert error % fijo == 0
            factor = 3**i*pow(2, puesto, potencia)
            cambios = [(error-factor*(pow(2, b*self.giro, potencia)-1)) % potencia
                       for b in range(3)]
            fijo *= 3
            b, = [b for b, u in enumerate(cambios) if u % fijo == 0]
            posiciones[i] += b*self.giro
            error = cambios[b]
        assert error == 0
        numerador = sum(3**i << p for i, p in enumerate(posiciones))
        t, cero = divmod(total-numerador, 3**self.r)
        assert cero == 0 and t > 0 and (t-c) % (self.m*3**(self.a+self.j)) == 0
        i, cero = divmod(t-c, self.m*3**(self.a+w))
        assert cero == 0 and 0 <= 2*i <= total
        n = self.modulo*i+resto
        assert pasos(n, self.j) == (t, w)
        verificar(t, self.d, reversed(posiciones), destino)
        b = self.d-2*self.r-self.j
        assert self.d+self.j <= 2*b and (destino << b) <= n
        return i


def probar(modulos, destinos, salida):
    assert modulos and destinos and min(modulos) > 0
    casos = 0
    with salida.open("w") as f:
        tabla = writer(f, lineterminator="\n")
        tabla.writerow(["M", "j", "a", "m", "D", "R", "restos", "casos", "bits_max_indice"])
        for modulo in modulos:
            modelo = Prefijo(modulo)
            restos = [*range(modulo+1), (1 << (7*modulo**2))-1]
            bits = 0
            for resto in restos:
                indices = {modelo.elegir(x, resto) for x in destinos}
                assert len(indices) == len(destinos)
                bits = max(bits, max(indices).bit_length())
            cantidad = len(restos)*len(destinos)
            tabla.writerow([modulo, modelo.j, modelo.a, modelo.m, modelo.d, modelo.r,
                            len(restos), cantidad, bits])
            casos += cantidad
    print("Módulos", len(modulos), "destinos", len(destinos), "caminos", casos)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--modulos", nargs="+", type=int, required=True)
    p.add_argument("--destinos", nargs="+", type=int, required=True)
    p.add_argument("--salida", type=Path, required=True)
    probar(**vars(p.parse_args()))
