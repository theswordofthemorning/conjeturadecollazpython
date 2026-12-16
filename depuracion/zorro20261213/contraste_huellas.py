"""Segunda enumeración por conjuntos y cierre iterativo. Python entero."""
import argparse
from pathlib import Path


def prefijo(a, plazo):
    valores = {a}
    for _ in range(plazo):
        a = a // 2 if a % 2 == 0 else (3*a + 1) // 2
        valores.add(a)
    return valores


def ampliar(inicios):
    pendientes = list(inicios)
    marcados = set()
    salida = set()
    while pendientes:
        a = pendientes.pop()
        if a in marcados:
            continue
        marcados.add(a)
        if a % 2:
            salida.add((3*a + 1) // 2)
        potencia = (a+1) & -(a+1)
        impar = (a+1) // potencia
        superior = (impar * pow(3, potencia.bit_length()-1, 4)) % 4 == 3
        if superior:
            salida.add(2*a + 1)
        if a > 1 and (a % 2 == 0 or not superior):
            pendientes.append(a // 2)
        if a > 1 and a % 4 == 1:
            pendientes.append((3*a + 1) // 4)
        if a % 3 == 2:
            pendientes.append((2*a - 1) // 3)
    return salida | marcados


class Anteriores:
    def __init__(self, n):
        self.limite = min(512*n, 1 << 30)
        self.bajos = bytearray(self.limite)
        self.altos = {}

    def incluir(self, sitios, grado):
        limite, bajos, altos = self.limite, self.bajos, self.altos
        for z in sitios:
            if z < limite:
                if not bajos[z] or bajos[z] > grado:
                    bajos[z] = grado
            elif altos.get(z, 4) > grado:
                altos[z] = grado

    def consultar(self, z):
        return (self.bajos[z] or 4) if z < self.limite else self.altos.get(z, 4)


def enumerar(h, plazo):
    n = 2**h
    anteriores = Anteriores(n)
    for k in range(2*n):
        x, y = 9*k+2, 81*k+20
        p, q = prefijo(x, plazo), prefijo(y, plazo)
        if k >= n:
            a = 12*(min(p)+1) > x and all(anteriores.consultar(z) > 2 for z in p)
            b = 12*(min(q)+1) > x and all(anteriores.consultar(z) > 2 for z in q)
            d = not p.isdisjoint(q)
            if (a and b) or ((a or b) and not d):
                u, v = ampliar(p), ampliar(q)
                izq = min(map(anteriores.consultar, u)) if a else 0
                der = min(map(anteriores.consultar, v)) if b else 0
                yield (k, a, b, d, a and 2*(min(p)+1) <= x, b and 2*(min(q)+1) <= x,
                       izq, der, not u.isdisjoint(v))
        anteriores.incluir({x, y}, 1)
        anteriores.incluir(p | q, 2)
        anteriores.incluir(ampliar(p | q), 3)


def cotejar(h, plazo, ruta):
    filas = 0
    with ruta.open(encoding="ascii") as entrada:
        for fila in enumerar(h, plazo):
            leida = tuple(map(int, entrada.readline().split()))
            if fila != leida:
                raise ValueError((h, plazo, fila, leida))
            filas += 1
        if entrada.read():
            raise ValueError("sobran filas")
    print(h, plazo, filas, "filas coincidentes", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int)
    parser.add_argument("plazo", type=int)
    parser.add_argument("ruta", type=Path)
    args = parser.parse_args()
    if min(args.h, args.plazo) < 0:
        parser.error("parámetros negativos")
    cotejar(args.h, args.plazo, args.ruta)
