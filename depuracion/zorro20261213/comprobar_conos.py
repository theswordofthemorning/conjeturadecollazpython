"""Certificado por filas del sistema sin truncar de Krasikov y Lagarias."""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import numpy as np


def cota(base, exponente, escala):
    # Comparar potencias de enteros, incluso si la raíz es exacta.
    p, q = exponente.numerator, exponente.denominator
    n = base.numerator**p * escala**q
    d = base.denominator**p
    i, j = 0, 2*escala
    while i+1 < j:
        m = (i+j)//2
        if m**q*d <= n:
            i = m
        else:
            j = m
    if not i**q*d <= n < (i+1)**q*d:
        raise ArithmeticError('cota incorrecta')
    return i


def comprobar(ruta, k, exponente, bloque):
    if not (2 <= k <= 20 and 0 < exponente <= 1 and bloque > 0):
        raise ValueError('parámetros')
    modulo = 3**k
    n = modulo//3
    if ruta.stat().st_size != 4*n:
        raise ValueError('longitud del vector')
    with ruta.open('rb') as datos:
        firma = sha256()
        for trozo in iter(lambda: datos.read(1 << 20), b''):
            firma.update(trozo)
    v = np.memmap(ruta, dtype='<u4', mode='r', shape=n)
    escala = 2**24
    a, b, c = [cota(x, exponente, escala) for x in (Fraction(1, 4), Fraction(3, 4), Fraction(3, 2))]
    print('k, exponente, filas, denominador, numeradores', k, exponente, n, escala, a, b, c)
    print('sha256', firma.hexdigest())
    print('mínimo, máximo', v.min(), v.max())
    if not v.min():
        raise ValueError('hay un cero')
    # El mayor producto, la suma y la resta caben con signo en 64 bits.
    if (a+b+c+escala)*(2**32-1) >= 2**63:
        raise OverflowError('entero con signo insuficiente')

    def principal(resto):
        return v[(resto % modulo)//3].astype(np.int64)

    for r in (2, 5, 8):
        margen, sitio, filas = 2**63, 0, 0
        for inicio in range(r, modulo, 9*bloque):
            m = np.arange(inicio, min(inicio+9*bloque, modulo), 9, dtype=np.int64)
            diferencia = a*principal(4*m)-escala*principal(m)
            if r != 5:
                p = (4*m-2)//3 if r == 2 else (2*m-1)//3
                if (p % 3 != 2).any():
                    raise ValueError('residuo auxiliar')
                minimo = np.minimum(principal(p), principal(p+n))
                diferencia += (b if r == 2 else c)*np.minimum(minimo, principal(p+2*n))
            j = int(diferencia.argmin())
            if diferencia[j] < margen:
                margen, sitio = int(diferencia[j]), int(m[j])
            filas += m.size
        print('resto, filas, margen mínimo, m', r, filas, margen, sitio)
        if margen < 0 or filas != n//3:
            raise ValueError('falló la verificación')
    print('Todas las desigualdades satisfechas.')


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--ruta', type=Path, required=True)
    p.add_argument('--k', type=int, required=True)
    p.add_argument('--exponente', type=Fraction, required=True)
    p.add_argument('--bloque', type=int, required=True)
    comprobar(**vars(p.parse_args()))
