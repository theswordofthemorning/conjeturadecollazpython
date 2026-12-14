"""Controles finitos del recuento por bloques y de las progresiones de un bit."""
import argparse
from math import comb


def paso(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def camino(x, h):
    sitios = {x}
    for _ in range(h):
        x = paso(x)
        sitios.add(x)
    return sitios


def estado(x, h):
    cuenta = 0
    for _ in range(h):
        cuenta += x % 2
        x = paso(x)
    return x, cuenta


def apto(x, y, g, h):
    a, s = estado(x, h)
    b, t = estado(y, h)
    return a == b and s == t + g


def rama(x, d):
    return (9**d * (4 * x + 1) - 1) // 4


def casilla(w, n, m):
    # Conservamos dos bits antes de dividir por cuatro.
    return ((pow(9, n, 2**(m + 3)) * (4 * w + 1) - 1) // 4) % 2**(m + 1)


def exactos(m, g, b):
    # En la hoja w, los sitios son a+3^p z y c+3^q z para toda cola z.
    # El recorrido de los dos hijos no usa paso ni estado.
    def recorrer(r, a, p, c, q):
        if p == q and a == c:
            return 2**r
        if abs(p - q) > r or r == 0:
            return 0
        total = 0
        for e in (0, 1):
            u, v = a + 3**p * e, c + 3**q * e
            i, j = u & 1, v & 1
            total += recorrer(r - 1, (3**i * u + i) >> 1, p + i,
                              (3**j * v + j) >> 1, q + j)
        return total

    aciertos = recorrer(m, 0, 0, b, g)
    sobrevivientes = sum(comb(m, j) for j in range(m + 1) if 1 - g <= 2 * j - m <= g)
    assert 2**m - aciertos >= sobrevivientes
    return aciertos


def cuentas(m, ancho):
    n = 2**m
    fila = [sum(apto(u, 729 * u, 6, m) for u in range(n))]
    assert fila[0] == exactos(m, 6, 0)
    for s in (0, 1):
        def exito(u, d):
            x = 2 * u + s
            return apto(x, rama(x, d), 2 * d, m + 1)

        for d in (1, 7):
            cantidad = sum(exito(u, d) for u in range(n))
            assert cantidad == exactos(m, 2 * d, (1 - 2 * s) * ((9**d - 1) // 8))
            fila.append(cantidad)
        fila.append(sum(all(exito(u, d) for d in range(1, ancho + 1)) for u in range(n)))
    return fila


def comprobar_bloque(m, fila):
    n = 2**m
    total = 0
    for k in range(17, 17 + 2 * n):
        x = 81 * k + 20
        total += apto(x, rama(x, 1), 2, m + 1)
    assert total == fila[1] + fila[4]
    for w, inicio in ((0, 17), (3, 21), (19, 2**70 + 3), (1466, 2**121)):
        orden = [casilla(w, inicio + i, m) for i in range(n)]
        assert sorted(orden) == list(range(w % 2, 2 * n, 2))
        if inicio < 100:
            for i, u in enumerate(orden):
                x = rama(w, inicio + i)
                assert x % (2 * n) == u
                for d in (1, 7):
                    real = bool(camino(x, m + 1) & camino(rama(x, d), m + 1))
                    assert real == apto(u, rama(u, d), 2 * d, m + 1)
    for p in (1, 2, 7, 31):
        total = 0
        for k in range(4**m - 1, 4**m - 1 + n):
            t = 3**p * (6 * k + 1) + 1
            assert t >= 3**(m + 1)
            real = bool(camino(t, m + 1) & camino(729 * t, m + 1))
            assert real == apto(t // 2, 729 * (t // 2), 6, m)
            total += real
        assert total == fila[0]
    if m >= 4:
        for i in range(n, 2 * n):
            a = 2 * i + 13
            x, u = 2**a - 1, casilla(0, i, m)
            real = bool(camino(x, a + 3 + m) & camino(729 * x, a + 3 + m))
            assert real == apto(u, rama(u, 7), 14, m + 1)
            assert u // 2 % 4 == i % 4
            if i % 4 == 0:
                v = u // 8
                assert real == apto(v, 3**16 * v + 1345211, 16, m - 2)


def controles_grandes():
    m, u = 17, 93211
    assert apto(u, 729 * u, 6, m) and not apto(u, 729 * u, 6, m - 1)
    for p in (1, 2, 7, 31):
        origen = 4**m - 1
        inversa = pow(3**(p + 1), -1, 2**m)
        for r in (0, u, u + 1):
            k = origen + ((r - (3**p + 1) // 2) * inversa - origen) % 2**m
            t = 3**p * (6 * k + 1) + 1
            assert (k + 1).bit_length() == 2 * m + 1 and (t // 2) % 2**m == r
            for l in (m, m + 1):
                assert bool(camino(t, l) & camino(729 * t, l)) == apto(r, 729 * r, 6, l - 1)
    print("u=93211 verificado en cuatro filas a 18 pasos y descartado a 17")
    for a in (684105279, 736487199, 1025462047, 1328278079):
        n = (a - 13) // 2 + 2**30
        x = casilla(0, n, 30)
        assert apto(x, rama(x, 7), 14, 31)
        assert not apto(x, rama(x, 7), 14, 30)
    print("Cuatro residuos de M verificados a 31 pasos desde la rama y descartados a 30")


def explorar_bit(x, hasta, extra, replicas):
    # Cada nueva altura h añade sólo un paso para los originales.
    a, b = x, 729 * x
    u, v = 1, 729
    for h in range(hasta + 1):
        if a <= 2 and b <= 2:
            y, z = a + u, b + v
            for l in range(min(extra, h // 10) + 1):
                if y == z:
                    t = x + 2**h
                    assert estado(t, h + l)[0] == estado(729 * t, h + l)[0]
                    m = max(0, l - 3)
                    for j in replicas:
                        # El índice h' puede superar 2^60. Control por residuos.
                        r = j * 2**m
                        assert pow(9, r, 2**l) == 1 % 2**l
                        if h + 4 * r <= hasta:
                            otro = x + 2**(h + 4 * r)
                            assert estado(otro, h + 4 * r + l)[0] == estado(729 * otro, h + 4 * r + l)[0]
                    return h, l, 4 * 2**m
                y, z = paso(y), paso(z)
        u *= 3 if a % 2 else 1
        v *= 3 if b % 2 else 1
        a, b = paso(a), paso(b)
    return None


def construir_bit(x, hasta, replicas):
    # Tras fijar w=1 mod 8, dirigir el resto del multiplicador común.
    from dirigir_siete import dirigir

    a, b = x, 729 * x
    for h in range(hasta + 1):
        if a <= 2 and b <= 2:
            break
        a, b = paso(a), paso(b)
    else:
        return None
    t = x + 2**h
    u, s = estado(t, h + 3)
    v, p = estado(729 * t, h + 3)
    w, m, _, _, _ = dirigir(u, v, 3**s, 3**(p + 6))
    # Levantar 9^i = 1+8w mod 2^(m+3), un bit en cada vuelta.
    i = 0
    for k in range(m):
        modulo = 2**(k + 4)
        if pow(9, i, modulo) != (1 + 8 * w) % modulo:
            i += 2**k
        assert pow(9, i, modulo) == (1 + 8 * w) % modulo
    l = m + 3
    if h + 4 * i < 10 * l:
        i += 2**m * ((10 * l - h - 4 * i + 4 * 2**m - 1) // (4 * 2**m))
    # Recalcular en el representante pequeño, sin formar 2^(h+4*i).
    a, s = estado(x, h)
    b, p = estado(729 * x, h)
    assert a in (1, 2) and b in (1, 2)
    r = 1 + 8 * w
    for j in replicas:
        assert pow(9, i + 2**m * j, 2**l) == r
        # Coincidencia de interceptos y pendientes para todas las colas.
        assert apto(a + 3**s * r, b + 3**(p + 6) * r, p + 6 - s, l)
        y = x + 2**h * (r + 2**l * j)
        assert apto(y, 729 * y, 6, h + l)
    return h, h + 4 * i, l, 4 * 2**m


def principal():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, nargs="+", required=True)
    parser.add_argument("--directo", type=int, required=True)
    parser.add_argument("--ancho", type=int, required=True)
    parser.add_argument("--centros", type=int, nargs="+", required=True)
    parser.add_argument("--hasta", type=int, required=True)
    parser.add_argument("--extra", type=int, required=True)
    parser.add_argument("--replicas", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if not __debug__ or min(*args.bits, args.directo, args.hasta, args.extra, *args.replicas) < 0:
        parser.error("Se necesitan controles activos y parámetros no negativos")
    if min(*args.centros, args.ancho) < 1:
        parser.error("Los centros y el ancho son positivos")
    print(f"Aciertos sobre 2^m. Cada terna incluye d=1, d=7, todos d=1…{args.ancho}")
    print("m total 729 par1 par7 parTodos impar1 impar7 imparTodos")
    for m in args.bits:
        fila = cuentas(m, args.ancho)
        if m <= args.directo:
            comprobar_bloque(m, fila)
        print(m, 2**m, *fila)
    print(f"Contraste con relojes independientes en los m de la tabla hasta {args.directo}")
    controles_grandes()
    print(f"Un bit tras entrar ambos en el ciclo. Exploración h≤{args.hasta}, l≤min({args.extra},h/10)")
    print("x h l periodo_suficiente_en_h")
    for x in args.centros:
        datos = explorar_bit(x, args.hasta, args.extra, args.replicas)
        print(x, *(datos if datos else ["sin testigo en el corte"]))
    print("Construcción por congruencias. x h_inicial H l periodo_suficiente_en_H")
    for x in args.centros:
        datos = construir_bit(x, args.hasta, args.replicas)
        print(x, *(datos if datos else ["sin entrada conjunta en el corte"]))


if __name__ == "__main__":
    principal()
