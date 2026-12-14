"""Comprobar el paso 33 por diferencias con signo y por traslación de residuos."""
import argparse


def paso(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


def camino(x, n):
    valores = [x]
    for _ in range(n):
        valores.append(paso(valores[-1]))
    return valores


def invertir(bits, largo):
    # Invertir la palabra de paridades en los enteros módulo potencias de dos.
    resto = 0
    for j in range(1, largo+1):
        resto *= 2
        if bits % 2:
            resto = (resto-1)*pow(3, -1, 2**j) % 2**j
        bits //= 2
    assert bits == 0
    return resto


def buscar(largo):
    # Se mantiene y=3^d x+k, permutando las dos entradas si d bajaría a −1.
    hojas = []
    visitados = 0

    def explorar(r, d, k, vuelta, bits):
        nonlocal visitados
        visitados += 1
        if d > r or abs(k) >= 3**r:
            return
        if r == 0:
            assert d == k == 0
            hojas.append(invertir(bits, largo))
            return
        if k % 2 == 0:
            explorar(r-1, d, k//2, vuelta, 2*bits)
            explorar(r-1, d, (3*k+1-3**d)//2, vuelta, 2*bits+1)
        else:
            explorar(r-1, d+1, (3*k+1)//2, vuelta, 2*bits+vuelta)
            if d:
                explorar(r-1, d-1, (k-3**(d-1))//2, vuelta, 2*bits+1-vuelta)
            else:
                explorar(r-1, 1, (1-3*k)//2, not vuelta, 2*bits+1-vuelta)

    # Los tres primeros pasos de ambos Z impares en el exponente son par, impar, par.
    explorar(largo-3, 14, (3**14-1)//8, False, 2)
    assert len(set(hojas)) == len(hojas)
    print("plazo", largo, "estados examinados", visitados, "residuos de Z menor", sorted(hojas))
    return hojas


def exponente(z, plazo):
    c = 1
    for j in range(3, plazo):
        if pow(3, c, 2**(j+1)) != (z+1) % 2**(j+1):
            c += 2**(j-2)
    assert 0 < c < 2**(plazo-2) and pow(3, c, 2**plazo) == z+1
    return c


def reuniones(a, plazo):
    # Un verificador distinto, con los dos valores afines en los parámetros 0 y 1.
    def datos(b):
        z = pow(3, b, 2**plazo)-1
        valores = camino(z, plazo)
        otros = camino(z+2**plazo, plazo)
        return [(valor, otro-valor) for valor, otro in zip(valores, otros)]

    # Se comparan los coeficientes de 3^(a-d). Hay que retirar el residuo de 3^b.
    def comparar(d):
        x = pow(3, a, 2**plazo)
        y = pow(3, a-d, 2**plazo)
        izq = datos(a)
        der = datos(a-d)
        for i, ((v, m), (w, n)) in enumerate(zip(izq, der)):
            if 3**d*m == n and 2**plazo*v-m*x == 2**plazo*w-n*y:
                return i
        return None

    assert a > 2*plazo
    return [(d, i) for d in range(1, plazo+1) if (i := comparar(d)) is not None]


def validar(a, z, copias):
    assert pow(3, a-14, 2**33) == z+1
    for t in copias:
        x = z+2**33*t
        y = 3**14*(x+1)-1
        izq, der = camino(x, 33), camino(y, 33)
        assert izq[32] != der[32] and izq[33] == der[33]
    lista = reuniones(a, 33)
    assert (14, 33) in lista
    if a in (684105279, 1328278079):
        assert lista == [(13, 33), (14, 33)]
    print("A", a, "altura de Z(A+1)", ((a+1) & -(a+1)).bit_length()+1,
          "bajadas y primeros pasos", lista)


def main():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument("--hasta", type=int, required=True)
    lector.add_argument("--copias", type=int, nargs="+", required=True)
    p = lector.parse_args()
    if not __debug__ or p.hasta < 129 or min(p.copias) < 0 or not {0, 1} <= set(p.copias):
        lector.error("Activar aserciones, incluir 0 y 1 y llegar al menos a A=129")
    assert not buscar(32)
    filas = sorted((exponente(z, 33)+14, z) for z in buscar(33))
    assert [a for a, _ in filas] == [684105279, 736487199, 1025462047, 1328278079]
    print("copias", *p.copias)
    for a, z in filas:
        validar(a, z, p.copias)
    casos = 0
    for a in range(39, p.hasta+1, 2):
        x = 2**a-1
        h = 33+max(0, (a-128)//3)
        izq, der = camino(x, a+h), camino(729*x, a+h)
        assert izq[a] == 3**a-1 and der[a] == 3**(a-14)-1
        assert set(izq[:a+34]).isdisjoint(der[:a+34])
        indices = {}
        for i, valor in enumerate(izq):
            indices.setdefault(valor, []).append(i)
        for j, valor in enumerate(der):
            if valor in indices:
                assert indices[valor] == [j] and j > a+33
        casos += 1
    print("pares originales hasta", p.hasta, "casos", casos)


if __name__ == "__main__":
    main()
