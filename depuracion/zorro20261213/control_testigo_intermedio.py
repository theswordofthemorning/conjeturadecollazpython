"""Certificados afines para separar récords consecutivos sin elegir un techo concreto."""
import argparse
import hashlib
from collections import Counter
from fractions import Fraction

from control_cierre_techo import fuente
from control_regreso_total import exigir, paso
from red_finita import indice_exterior


def familias(tope):
    # n=2^d a+n0, valor presente 27·3^w a+x0 con a natural.
    pila = [(0, 1, 0, 20)]
    while pila:
        d, tres, n, x = pila.pop()
        if d and x % 27 == 20:
            if tres > 2**d:
                exigir(x > 27*n+20, (d, tres, n, x))
                yield d, tres, n, x//27
                continue
            if x > 27*n+20:
                continue
        if d == tope:
            continue
        for e in (1, 0):
            z = x+e*27*tres
            pila.append((d+1, tres*(3 if z % 2 else 1), n+e*2**d, paso(z)))


def fuente_afin(tres, k):
    a, b = 36*tres, 36*k+27
    while b % 3 == 0 and a % 3 == 0:
        a, b = 2*(a//3), 2*(b//3)
    if a % 3 == 0:
        return a, b-1
    return None


def interior(a, b, N, n):
    # Al retroceder tres pasos o más ninguna nueva entrada puede
    # introducir una marca de índice mayor o igual que n.
    if a % 108:
        return False
    m = indice_exterior(0, b)
    if m is None:
        return True
    return m < n and a <= (36 if b % 36 == 26 else 108)*N


def buscar(d, tres, n, k, tope):
    fuente_k = fuente_afin(tres, k)
    if fuente_k is None:
        return None
    A, B = fuente_k
    N = 2**d
    if A % 18 == 0 and B % 18 == 13 and A <= 18*N and B < 18*n+13:
        return "rama", A//18, B//18, 0
    pila = [(0, 27*tres, 27*k+20)]
    while pila:
        i, a, b = pila.pop()
        if i >= 3 and not interior(a, b, N, n):
            continue
        if i >= 2 and a <= A and b < B and a <= 24*N and b <= 24*n+16:
            return "orbita", a, b, i
        if i == tope:
            continue
        pila.append((i+1, 2*a, 2*b))
        if a % 3 == 0 and b % 3 == 2:
            pila.append((i+1, 2*a//3, (2*b-1)//3))
    return None


def avanzar(a, b):
    exigir(a % 2 == 0, (a, b))
    return paso(a+b)-paso(b), paso(b)


def verificar(d, tres, n, k, certificado):
    # Volver a comprobar en sentido directo todas las congruencias
    # y las comparaciones de los coeficientes e interceptos.
    N = 2**d
    a, b = 27*N, 27*n+20
    for i in range(d):
        a, b = avanzar(a, b)
        exigir(a % 27 == 0, (a, b))
        if i+1 < d and b % 27 == 20:
            exigir(a <= 27*N and b <= 27*n+20, (i, a, b))
    exigir((a, b) == (27*tres, 27*k+20) and tres > N and k > n, (d, tres, n, k))
    A, B = fuente_afin(tres, k)
    exigir((B, A+B) == (fuente(k), fuente(tres+k)), (A, B))
    q, x, y, i = certificado
    if q == "rama":
        exigir((A, B) == (18*x, 18*y+13) and x <= N and y < n, certificado)
        return
    exigir(0 < y < B and x <= A and x <= 24*N and y <= 24*n+16 and i >= 2, certificado)
    for j in range(1, i+1):
        x, y = avanzar(x, y)
        if 2 <= j < i:
            exigir(x % 27 == 0, (certificado, j))
            if y % 27 == 20:
                exigir(x <= 27*N and y < 27*n+20, (certificado, j))
    exigir((x, y) == (a, b), certificado)


def calcular(tope, inversa):
    masa = Counter()
    cantidades = Counter()
    huella = hashlib.sha256()
    for d, tres, n, k in familias(tope):
        p = tres*4**(tope-d)
        masa["visitas"] += p
        certificado = buscar(d, tres, n, k, inversa)
        if certificado is None:
            continue
        verificar(d, tres, n, k, certificado)
        huella.update(f"{d} {tres} {n} {k} {certificado}\n".encode("ascii"))
        masa[certificado[0]] += p
        cantidades[d] += 1
    peso = masa["rama"]+masa["orbita"]
    exigir(peso <= masa["visitas"] <= 4**tope, masa)
    p = Fraction(peso, 4**tope)
    ritmo = Fraction(72632975610420, 10**14)*(1+p)
    print("Profundidades directa e inversa", tope, inversa)
    print("Familias por longitud", sorted(cantidades.items()))
    print("Pesos enteros", sorted(masa.items()), "sobre", 4**tope)
    print("Probabilidad certificada", p)
    print("Cota inferior de ritmo por 10^12 truncada hacia abajo", int(10**12*ritmo))
    print("SHA256 de los certificados en orden de recorrido", huella.hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directa", type=int, required=True)
    parser.add_argument("--inversa", type=int, required=True)
    args = parser.parse_args()
    if args.directa < 1 or args.inversa < 2:
        parser.error("La profundidad directa debe ser positiva y la inversa al menos dos")
    calcular(args.directa, args.inversa)


if __name__ == "__main__":
    main()
