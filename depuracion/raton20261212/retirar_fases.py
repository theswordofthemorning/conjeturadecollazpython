"""Control entero de los traslados y de la barrera que persiste en −472."""

import argparse
from fuego_once import certificar, cortos, perfil

# h, d, e, b, f, m, cruce
FILAS = (
    (1, 1, 15, 472, 25, 0, 0),
    (5, 1, 22, 118, 23, 3, 1),
    (7, 2, 18, 280, 16, 5, 0),
    (17, 2, 22, 8992, 28, 2, 1),
    (25, 1, 21, 10870, 22, 5, 1),
    (55, 3, 44, 1198, 47, 1, 0),
    (41, 4, 69, 7738, 75, 1, 0),
    (61, 1, 71, 340, 74, 0, 1),
    (91, 1, 70, 11476, 68, 6, 1),
    (10, 1, 53, 472, 55, 3, 1),
    (136, 3, 85, 4666, 87, 2, 0),
    (68, 6, 72, 4672, 53, 16, 0),
    (34, 1, 53, 7744, 58, 2, 1),
)
PARES = FILAS[-4:]


def avanzar(n, pasos):
    for _ in range(pasos):
        n = (3*n+1)//2 if n % 2 else n//2
    return n


def candidato(n, d):
    for _ in range(d):
        n = 9*n+2
    return n


def traslado(fila, t):
    h, d, e, b, f, m, cruce = fila
    x = (t << e)-h
    y = (3**m*t << f)-b
    assert y > x > 0 and x % 15 == y % 15 == 11 and y % 2 == 0
    if h % 2 == 0:
        assert y % 27 != 2 and (y+b) % 2**53 == 0
    derecha = (avanzar(y, f), avanzar(9*y+2, f))
    izquierda = (avanzar(x, e), avanzar(candidato(x, d), e))
    assert izquierda == derecha[::1-2*cruce]
    return x, y


def posicion(b, h):
    # Reconstruir los 48 bits del único candidato a regreso.
    j = 0
    for k in range(48):
        modulo = 2**(k+4)
        validos = [i for i in (j, j+2**k)
                   if (pow(9, i, modulo)*(4*b-1)-(4*h-1)) % modulo == 0]
        assert len(validos) == 1
        j, = validos
    assert (pow(9, j, 2**55)*(4*b-1)-(4*h-1)) % 2**55
    return j


def familias(alturas, copias):
    total = 0
    print("h d e b f m cruce | primera pareja con altura exacta e")
    for fila in FILAS:
        h, _, e, *_ = fila
        for a in sorted(set([0]+alturas)):
            t = ((11+h)*pow(2, -e-a, 15)) % 15
            t += 15*(1-t % 2)
            if a == 0:
                print(*fila, "|", *traslado(fila, t))
            for v in copias:
                traslado(fila, (t+30*v) << a)
                total += 1
        # Dos evaluaciones con parámetros consecutivos fijan cada función afín.
        u = (11+h)*pow(2, -e, 15) % 15 or 15
        traslado(fila, u)
        traslado(fila, u+15)
    print(total, "parejas a altura exacta y dos puntos afines por fila")
    print("b | posiciones módulo 2^51 en orden 10, 136, 68, 34, todas fallan módulo 2^55")
    for _, _, _, b, *_ in PARES:
        print(b, "|", *(posicion(b, fila[0]) for fila in PARES))


def ocho(copias):
    for v in copias:
        u = 6+15*v
        x, z = 256*u-10, 27*u-1
        assert x % 15 == z % 15 == 11 and z < 9*z+2 < x
        assert avanzar(x, 8) == 9*z+2 and avanzar(9*x+2, 8) == z
    print("Traslados de ocho pasos desde −10", len(copias))


def profundidad(k):
    pasos = 0
    while k % 3**15 == 4076733:
        r = 2383325+2**23*(k//3**15)
        assert r < k
        x, y = 15*k+11, 15*r+11
        assert x % 27 == 2 and y % 2 == 0
        assert avanzar(y, 23) == x and avanzar(9*y+2, 23) == 9*x+2
        k = r
        pasos += 1
    return pasos, k


def cadenas(alturas, profundidades):
    total = 0
    for h, *_ in FILAS:
        for a in alturas:
            dos = 2**(a+1)
            inicio = ((2**a-11-h)*pow(15, -1, dos)) % dos
            for d in profundidades:
                tres = 3**(15*d)
                v = (-6281889*pow(5960299, -1, tres)) % tres
                k = inicio+dos*((v-inicio)*pow(dos, -1, tres) % tres)
                if (5960299*k+6281889) % (3*tres) == 0:
                    k += dos*tres
                assert (15*k+11+h) % dos == 2**a
                n, r = profundidad(k)
                assert n == d
                assert 2**(23*n)*(5960299*k+6281889) == 3**(15*n)*(5960299*r+6281889)
                total += 1
    print(total, "cadenas a altura y profundidad exactas")
    for k in (0, 4076732, 4076733, 4076734, 4076733+3**15):
        print("índice", k, "descensos y base", *profundidad(k))


def barrera(tope):
    if tope < 177:
        raise ValueError("El corte debe incluir el paso 176")
    a = perfil(472, 0, tope)
    certificar(a, tope)
    casos = []
    total = 0
    maximo = 0
    for d in range(1, 8):
        b = perfil(472, d, tope)
        certificar(b, tope)
        maximo = max(maximo, max(fila[1] for fila in b))
        assert all(p[1:3] != q[1:3] for p, q in zip(a[:177], b[:177]))
        for (i, z, _, f), (j, y, _, g) in cortos(a[:tope], b[:tope]):
            total += 1
            if z == y or (z-y) % min(f, g):
                continue
            m = max(i, j)
            den = (f << (m-i))-(g << (m-j))
            if den == 0 or abs(den) > abs(z-y):
                continue
            u, resto = divmod(z-y, den)
            x = (u << m)-472
            if resto == 0 and x > 0:
                assert avanzar(x, i) == avanzar(candidato(x, d), j)
                casos.append((d, i, j, u, x))
    assert casos == [(1, 1, 9, 1, 40)]
    print("−472, corte", tope, "máxima magnitud", maximo, "parejas", total)
    print("Excepciones positivas (d, i, j, u, x)", casos)


def main():
    lector = argparse.ArgumentParser(description=__doc__)
    for nombre in ("alturas", "copias", "profundidades"):
        lector.add_argument("--"+nombre, nargs="+", type=int, required=True)
    lector.add_argument("--corte", type=int, required=True)
    datos = lector.parse_args()
    if min(datos.alturas+datos.copias+datos.profundidades) < 0:
        lector.error("Los parámetros deben ser naturales")
    familias(datos.alturas, datos.copias)
    ocho(datos.copias)
    cadenas(datos.alturas, datos.profundidades)
    barrera(datos.corte)


if __name__ == "__main__":
    main()
