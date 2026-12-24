"""R582–594. Recuento exacto, separado de las pruebas sobre todos los enteros."""
from functools import cache


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


@cache
def ficha(x):
    assert x > 0
    if x == 1:
        return 0, 0, 0, 0
    d, w, s, _ = ficha(T(x))
    d += 1
    w += x % 2
    assert s+2*(x % 2)-1 == 2*w-d
    h = 2*w-d
    return d, w, h, 9*h+(x**8).bit_length()-1


def corte(x, d):
    for _ in range(d):
        x = T(x)
    return x


def encuentro(x, y):
    # Primer paso de x que toca el camino de y. Los ciclos siguen tras 1.
    a, t = {}, 0
    while y not in a:
        a[y] = t
        t += 1
        y = T(y)
    d = 0
    while x not in a:
        d += 1
        x = T(x)
    return d, a[x], x


def records(N):
    mejor = -1
    datos = []
    for n in range(1, N+1):
        if not n % 3:
            continue
        d, w, h, f = ficha(n)
        if f <= mejor:
            continue
        mejor = f
        if n == 1:
            continue
        y = T(n)
        assert n % 2 and y % 9 in (2, 8) and ficha(y)[2] == h-1
        probados = 0
        j, p = 1, 3
        while 2*p <= 3*y:
            for x in range((12*y+13*p-1)//(13*p), 3*y//(2*p)+1):
                if j == 1 and not x % 3:
                    continue
                delta = ficha(x)[2]-ficha(y)[2]
                assert delta < 2*j
                assert j == 1 or 9*delta < 13*j+10
                probados += 1
            j, p = j+1, p*3
        datos.append((n, y, f, d, w, h, probados))
    print("Límite de n, récords mayores que uno, pares (x,j)", N, len(datos),
          sum(r[-1] for r in datos))
    print("n, V, marca, tiempo de n, peso de n, saldo de n, pares (x,j)")
    for r in datos:
        print(*r)
    return datos


def ejemplo(y):
    a, b = (4*y+38)//39, y//6
    print("V, cota inferior y superior, cantidad, cociente", y, a, b, b+1-a, y//9)
    print("Vecino, saldo, diferencia, fechas x e y, punto común")
    for x in sorted({a, b, y//9}):
        print(x, ficha(x)[2], ficha(x)[2]-ficha(y)[2], *encuentro(x, y))


def inversa(K):
    v = 2
    for _ in range(K):
        a, t = divmod(v, 3)
        u = (2*a, 4*a+1, 16*a+9)[t]
        assert u > 1
        x, y = 3*u-1, 3*v-1
        assert corte(x, 2**t) == y
        assert ficha(x)[3] > ficha(y)[3]
        v = u
    print("Pasos inversos, extremo, marca", K, 3*v-1, ficha(3*v-1)[3])


def plazo(y, R, D):
    assert y >= 13*9*(R+1)
    m = 2**D*y+1
    z = y+2**D*m*9
    assert z % 9 in (2, 8) and ficha(z)[0] > 0
    prefijo = {corte(z, k) for k in range(D+1)}
    primero = None
    for j in (1, 2):
        u = z//3**j
        for x in range(u-R, u+R+1):
            assert ficha(x)[0] > 0
            if j == 1 and not x % 3:
                continue
            assert all(corte(x, d) not in prefijo for d in range(D+1))
            # El tramo completo hasta la entrada al ciclo certifica la reunión.
            d, k, v = encuentro(x, z)
            assert max(d, k) > D
            if j == 2:
                t = min((max(i, o), x, i, o) for i, o in citas(x, z))
                primero = t if primero is None else min(primero, t)
    print("Base, V elevada, radio, plazo, primer plazo, vecino de V/9, sus dos fechas y destino",
          y, z, R, D, *primero, corte(primero[1], primero[2]))


def citas(x, y):
    a, b = {}, {}
    for z, r in ((x, a), (y, b)):
        i = 0
        while z not in r:
            r[z] = i
            z = T(z)
            i += 1
    for z in a.keys() & b.keys():
        yield a[z], b[z]


if __name__ == "__main__":
    tabla = records(100000)
    ejemplo(47)
    ejemplo(tabla[-1][1])
    inversa(100)
    plazo(3485, 10, 12)
