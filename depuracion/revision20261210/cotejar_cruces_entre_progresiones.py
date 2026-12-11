"""Construye familias enteras de citas entre dos progresiones prescritas."""
import argparse
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from math import gcd

from cotejar_una_progresion_suficiente import paso


def factorizar_potencia(n, primo):
    exponente = 0
    while n % primo == 0:
        n //= primo
        exponente += 1
    return exponente, n


def ruta_modular(desde, hasta, q):
    desde %= q
    hasta %= q
    cola = deque([desde])
    padres = {desde: None}
    inverso = pow(3, -1, q)
    while hasta not in padres:
        z = cola.popleft()
        for letra, hijo in (('E', 2*z % q), ('O', (2*z-1)*inverso % q)):
            if hijo not in padres:
                padres[hijo] = z, letra
                cola.append(hijo)
    letras = []
    while hasta != desde:
        hasta, letra = padres[hasta]
        letras.append(letra)
    return ''.join(reversed(letras))


@dataclass
class Rectas:
    x: int
    paso_x: int
    sitio: int
    paso_sitio: int

    def restringir(self, indice, periodo):
        self.x += indice*self.paso_x
        self.sitio += indice*self.paso_sitio
        self.paso_x *= periodo
        self.paso_sitio *= periodo

    def invertir(self, letra):
        if letra == 'E':
            self.sitio *= 2
            self.paso_sitio *= 2
            return
        if self.paso_sitio % 3:
            indice = (2-self.sitio)*pow(self.paso_sitio, -1, 3) % 3
            self.restringir(indice, 3)
        self.sitio, resto = divmod(2*self.sitio-1, 3)
        assert resto == 0
        self.paso_sitio = 2*self.paso_sitio//3


def preparar_sitio(resto, modulo):
    x = resto or modulo
    lineas = Rectas(x, modulo, x, modulo)
    if modulo % 3:
        lineas.restringir(int(x % 3 == 0), 3)
    j = 0
    if lineas.sitio % 3 == 0:
        while lineas.sitio % 2 == 0 and lineas.paso_sitio % 2 == 0:
            lineas.sitio //= 2
            lineas.paso_sitio //= 2
            j += 1
        if lineas.paso_sitio % 2:
            lineas.restringir(int(lineas.sitio % 2 == 0), 2)
        assert lineas.sitio % 2
        lineas.sitio = paso(lineas.sitio)
        lineas.paso_sitio = 3*lineas.paso_sitio//2
        j += 1
    assert lineas.sitio % 3 and lineas.sitio <= 2*lineas.x
    return lineas, j


def cruce(r, d, s, m, factor):
    lineas, j = preparar_sitio(r, d)
    bits, impar = factorizar_potencia(m, 2)
    trits, q = factorizar_potencia(impar, 3)
    lineas.restringir(0, q//gcd(q, lineas.paso_sitio))
    presupuesto, _ = factorizar_potencia(lineas.paso_sitio, 3)
    letras = []

    def seguir(letra):
        lineas.invertir(letra)
        letras.append(letra)

    for _ in range(presupuesto):
        while lineas.sitio % 9 not in (2, 8):
            seguir('E')
        seguir('O')
    assert lineas.paso_sitio % 3
    # Ganancia respecto del sitio unitario. La ruta modular posterior
    # puede duplicar a lo sumo q-1 veces y la cola binaria a lo sumo bits.
    ganancia = Fraction(2**len(letras), 3**presupuesto)
    expansion = (2*factor) << (q-1+bits)
    while expansion*ganancia >= 1:
        seguir('O')
        ganancia *= Fraction(2, 3)
    valor = s
    paridades = []
    for _ in range(bits):
        paridades.append('O' if valor % 2 else 'E')
        valor = paso(valor)
    for letra in ruta_modular(lineas.sitio, valor, q):
        seguir(letra)
    for letra in reversed(paridades):
        seguir(letra)
    tres = 3**trits
    indice = (s-lineas.sitio)*pow(lineas.paso_sitio, -1, tres) % tres
    lineas.restringir(indice, tres)
    assert lineas.sitio % m == s and lineas.paso_sitio % m == 0
    assert lineas.x % d == r and lineas.paso_x % d == 0
    assert 0 < factor*lineas.sitio < lineas.x
    assert 0 < factor*lineas.paso_sitio < lineas.paso_x
    return lineas, j, ''.join(reversed(letras))


def comprobar(lineas, j, palabra):
    # Comparación directa de las dos funciones afines en el parámetro entero.
    # Que el incremento siga siendo par comprueba la paridad en toda la clase.
    def avanzar(base, incremento, prefijo):
        for esperada in prefijo:
            assert incremento % 2 == 0
            if esperada is not None:
                assert (base % 2 == 1) == (esperada == 'O')
            incremento = incremento*(3 if base % 2 else 1)//2
            base = paso(base)
        return base, incremento

    assert avanzar(lineas.x, lineas.paso_x, [None]*j) == avanzar(
        lineas.sitio, lineas.paso_sitio, palabra)
    for k in (0, 1, 19):
        y = lineas.sitio+k*lineas.paso_sitio
        for letra in palabra:
            assert y % 2 == int(letra == 'O')
            y = paso(y)
        x = lineas.x+k*lineas.paso_x
        for _ in range(j):
            x = paso(x)
        assert x == y


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--modulos-hasta', type=int, required=True)
    ap.add_argument('--factor', type=int, required=True)
    ap.add_argument('--parejas', nargs='*', default=[], help='r,d,s,m,factor separados por comas.')
    args = ap.parse_args()
    if min(args.modulos_hasta, args.factor) < 1:
        ap.error('El módulo y la separación deben ser positivos.')
    cuenta = max_j = max_h = 0
    for d in range(1, args.modulos_hasta+1):
        for r in range(d):
            for m in range(1, args.modulos_hasta+1):
                for s in range(m):
                    lineas, j, palabra = cruce(r, d, s, m, args.factor)
                    comprobar(lineas, j, palabra)
                    cuenta += 1
                    max_j = max(j, max_j)
                    max_h = max(len(palabra), max_h)
    print(f'{cuenta} pares ordenados de clases, módulos 1 a {args.modulos_hasta}, '
          f'factor {args.factor}. Máximos observados j={max_j}, h={max_h}.')
    for pareja in args.parejas:
        r, d, s, m, factor = map(int, pareja.split(','))
        if not (0 <= r < d and 0 <= s < m and factor > 0):
            ap.error('Se requieren restos reducidos y módulos y factor positivos.')
        lineas, j, palabra = cruce(r, d, s, m, factor)
        comprobar(lineas, j, palabra)
        print(f'Destino {r} mod {d}, visitante {s} mod {m}, factor {factor}: '
              f'j={j}, h={len(palabra)}, x={lineas.x}+{lineas.paso_x}k, '
              f'a={lineas.sitio}+{lineas.paso_sitio}k.')
