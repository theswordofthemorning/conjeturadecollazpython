"""Construye y lee en ambos sentidos los enlaces de 64 impares de Codex B.

La entrada de --lista son restos de los padres. --desde y --hasta reciben
viajeros concretos. --clasico repite cada paso hasta la última V. Con
--todos el número de cifras es grande, por lo que se dan huellas en vez
de imprimir los índices completos.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import sys

M = 589824
FUENTE = (Path(__file__).resolve().parents[3] /
          "depuracion/zorro20261213/padres_tres_20261215.txt")
PADRES = tuple(int(fila.split()[0]) for fila in FUENTE.read_text().splitlines())
BAJADAS = {0: 9, 1: 7, 3: 3, 6: 15, 7: 13}
assert len(PADRES) == len(set(PADRES)) == 6800 and tuple(sorted(PADRES)) == PADRES


def arranque(x):
    peso = 0
    for _ in range(16):
        if x & 1:
            x = 3*x+1
            peso += 1
        x >>= 1
    return x, peso


ORIGEN = {r: arranque(r) for r in PADRES}
INVERSA = {}
for r, (g, p) in ORIGEN.items():
    assert r % 4 == 3 and (p, g) not in INVERSA and g < 3**(p+2)
    INVERSA[p, g] = r
PESOS = sorted({p for g, p in ORIGEN.values()})
for p, g in INVERSA:
    assert all((q, g % 3**(q+2)) not in INVERSA for q in PESOS if q < p)


def V(x):
    return 3*x+1


@dataclass(frozen=True)
class Enlace:
    u: int
    v: int
    b: int
    h: int

    def avanza(self, i):
        assert i >= self.u and (i-self.u) % (1 << self.b) == 0
        return self.v+3**self.h*((i-self.u) >> self.b)


@lru_cache(maxsize=20000)
def enlace(r, s):
    """A + 3^h u = D + 2^b v con 0 ≤ u < 2^b y 0 ≤ v < 3^h."""
    if r not in ORIGEN or s not in ORIGEN:
        raise ValueError("Se necesitan restos de la lista de 6800 padres")
    g, p = ORIGEN[r]
    l = BAJADAS[s % 9]
    b, h = 80+l, 63+p
    m, n = 1 << b, 3**h
    A = (g+1)*3**61
    D, resto = divmod((V(s) << l)+1, 27)
    D <<= 64
    assert resto == 0 and 0 < A <= n and 0 < D <= m
    u = ((D-A)*pow(n, -1, m)) % m
    v, resto = divmod(A+n*u-D, m)
    assert resto == 0 and 0 <= v < n
    return Enlace(u, v, b, h)


def construir(lista, regla=enlace):
    """Añade un enlace al principio. j ajusta el parámetro del tramo previo."""
    if len(lista) < 2:
        raise ValueError("Se necesitan al menos dos padres")
    u = v = B = H = 0
    pot = 1
    for i in range(len(lista)-2, -1, -1):
        e = regla(lista[i], lista[i+1])
        n = 3**e.h
        j = ((e.v-u)*pow(2, -B, n)) % n
        k, resto = divmod((j << B)+u-e.v, n)
        assert resto == 0 and 0 <= k < 1 << B
        u = e.u+(k << e.b)
        v += pot*j
        B += e.b
        H += e.h
        pot *= n
    assert 0 <= u < 1 << B and 0 <= v < pot == 3**H
    return Enlace(u, v, B, H)


def siguiente(x):
    """Lee el enlace sin conocer el padre de destino."""
    if x <= 0 or x % M not in ORIGEN:
        return None
    g = arranque(x)[0]
    if (g+1) % (1 << 64):
        return None
    cima = ((g+1) >> 64)*3**64-1
    l = (cima & -cima).bit_length()-2
    if l not in BAJADAS.values():
        return None
    y, resto = divmod((cima >> l)-1, 3)
    s = y % M
    if resto or s not in ORIGEN or l != BAJADAS[s % 9]:
        return None
    assert 0 < x < y
    return y


def anterior(y):
    """Cancela la V. Hay como máximo una lectura entre los seis pesos."""
    if y <= 0 or y % M not in ORIGEN:
        return None
    l = BAJADAS[y % 9]
    k, resto = divmod((V(y) << l)+1, 3**64)
    if resto:
        return None
    g = (k << 64)-1
    socios = []
    for peso in PESOS:
        t, c = divmod(g, 3**(peso+2))
        r = INVERSA.get((peso, c))
        if r is not None:
            socios.append(r+M*t)
    if not socios:
        return None
    x, = socios
    assert 0 < x < y and siguiente(x) == y
    return x


def control(lista, e, fila=0, clasico=False):
    """Reconstruye la cadena en sentido directo y repite C si se pide."""
    t = e.u+(fila << e.b)
    x0 = x = lista[0]+M*t
    pasos = 1
    for r, s in zip(lista, lista[1:]):
        a = enlace(r, s)
        t = a.avanza(t)
        y = s+M*t
        assert x < y
        if len(lista) <= 200:
            assert siguiente(x) == y and anterior(y) == x
        if clasico:
            z = V(x)
            mayor = z
            for _ in range(a.b+a.h):
                if z > mayor:
                    mayor = z
                previo = z
                z = V(z) if z & 1 else z >> 1
                assert z > x
            assert z == V(y) and previo == 2*z and mayor <= 65536*z
            assert 262144*x < z and x % M == r and y % M == s
        pasos += a.b+a.h
        x = y
    assert x == lista[-1]+M*(e.v+fila*3**e.h) and pasos == e.b+e.h+1
    return x0, x


def huella(x):
    return sha256(x.to_bytes((x.bit_length()+7)//8, "big")).hexdigest()


def muestra(lista, clasico):
    e = construir(lista)
    x, y = control(lista, e, clasico=clasico)
    if len(lista) <= 200:
        for n in (1, 2, 7):
            control(lista, e, n, clasico=True)
    if len(lista) <= 10:
        print("Padres", *lista)
    else:
        print("Padres", len(lista), "inicio", lista[0], "final", lista[-1])
    print("Bits de t al inicio", e.b, "tritos al final", e.h)
    print("Pasos de V a V", e.b+e.h, "desde el primer impar", e.b+e.h+1)
    if e.b < 2000:
        print("u", e.u, "v", e.v)
        print("Inicio", x, "final", y, "última V", V(y))
    else:
        print("Bits de los viajeros extremos", x.bit_length(), y.bit_length())
        for nombre, valor in (("u", e.u), ("v", e.v), ("inicio", x), ("final", y)):
            print("SHA-256", nombre, huella(valor))
    if clasico:
        print("Recorrido clásico completo conforme en n=0")


def lee(x, funcion, limite):
    for _ in range(limite):
        print(x, "padre", x % M)
        y = funcion(x)
        if y is None:
            print("Sin enlace en ese sentido bajo la regla de 64 impares")
            return
        x = y
    print(x, "padre", x % M, "límite de impresión alcanzado")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    grupo = p.add_mutually_exclusive_group()
    grupo.add_argument("--lista", nargs="+", type=int)
    grupo.add_argument("--todos", action="store_true")
    grupo.add_argument("--desde", type=int)
    grupo.add_argument("--hasta", type=int)
    p.add_argument("--limite", type=int, default=12)
    p.add_argument("--clasico", action="store_true")
    args = p.parse_args()
    if not __debug__:
        p.error("Ejecutar sin -O para conservar las comprobaciones")
    if args.limite < 1:
        p.error("Límite positivo")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if args.desde is not None:
        lee(args.desde, siguiente, args.limite)
    elif args.hasta is not None:
        lee(args.hasta, anterior, args.limite)
    elif args.lista:
        muestra(args.lista, args.clasico)
    elif args.todos:
        muestra(PADRES, args.clasico)
    else:
        print("Cantidad por peso", sorted(Counter(p for g, p in ORIGEN.values()).items()))
        print("Cantidad por resto", sorted(Counter(r % 9 for r in PADRES).items()))
        for lista in ([27, 91], [27, 327679, 524287, 27], [327679]*3):
            muestra(lista, True)
        muestra(PADRES, False)


if __name__ == "__main__":
    main()
