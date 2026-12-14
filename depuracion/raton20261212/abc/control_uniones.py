"""Control de congruencias, empalmes y ternas sin estimar la constante de abc."""
import argparse
from collections import Counter
from functools import lru_cache
from math import gcd


def trayectoria(x, n):
    xs = [x]
    for _ in range(n):
        y = xs[-1]
        xs.append((3 * y + 1) // 2 if y % 2 else y // 2)
    return xs


@lru_cache(maxsize=None)
def datos(palabra):
    posiciones = [i for i, o in enumerate(palabra) if o]
    c = sum((1 << i) * 3 ** j for j, i in enumerate(reversed(posiciones)))
    return len(posiciones), c


def residuo(bits):
    p, c = datos(bits)
    return (-c * pow(3 ** p, -1, 1 << len(bits))) % (1 << len(bits))


def comprobar_terna(u, v, i, j, d, cuenta):
    a, b = 3 ** i * u, (1 << j) * v
    assert b - a == d and a and b
    cuenta["ternas"] += 1
    if not d:
        cuenta["cero"] += 1
        assert u % (1 << j) == 0 and v % (3 ** i) == 0
        return
    g = gcd(a, b)
    cuenta["divisor_comun"] += int(g > 1)
    x, y, z = sorted([abs(a) // g, abs(b) // g, abs(d) // g])
    assert x + y == z and x > 0 and gcd(x, y) == 1
    # Todos los primos de xyz deben dividir R. Basta elevar R a tantos
    # bits como tiene xyz para ensayar simultáneamente todos los primos.
    r = 6 * abs(u * v) * (abs(d) // g)
    assert pow(r, (x * y * z).bit_length(), x * y * z) == 0


def piezas(xs, bits, inicio, fin, cuenta):
    bloque = bits[inicio:fin]
    n = fin - inicio
    q, _ = datos(bloque)
    for h in range(1, n + 1):
        if bloque[h:] != bloque[:-h]:
            continue
        salto = xs[inicio + h] - xs[inicio]
        if not salto:
            cuenta["retorno"] += 1
            continue
        k, resto = divmod(salto, 1 << (n - h))
        assert not resto
        peso, entrada = datos(bloque[:h])
        final, salida = datos(bloque[-h:])
        d = 3 ** peso - 2 ** h
        assert peso == final and d % 2
        assert d * xs[inicio] + entrada == (1 << n) * k
        assert d * xs[fin] + salida == 3 ** q * k
        assert (1 << n) * abs(k) <= 3 ** h * (xs[inicio] + 1)
        cuenta["piezas"] += 1
        yield h, d, entrada, salida, k, q


def empalmes(n):
    cuenta = Counter()
    signos = Counter()
    for x in range(1, 2 ** n + 1):
        xs = trayectoria(x, n)
        bits = tuple(y % 2 for y in xs[:-1])
        izquierdas = [list(piezas(xs, bits, 0, a, cuenta)) for a in range(n)]
        derechas = [list(piezas(xs, bits, b, n, cuenta)) for b in range(n)]
        for a in range(1, n):
            for b in range(a, n):
                g = b - a
                p, hueco = datos(bits[a:b])
                assert hueco <= (1 << (g - p)) * 3 ** p
                for h, d, _, izq, k, q in izquierdas[a]:
                    for j, e, der, _, l, _ in derechas[b]:
                        enlace = d * e * hueco + 2 ** g * d * der - 3 ** p * e * izq
                        assert abs(enlace) <= 3 ** (h + j + p + 1) * 2 ** (g - p)
                        comprobar_terna(e * k, d * l, q + p, g + n - b, enlace, cuenta)
                        signos[("+" if k > 0 else "-") + ("+" if l > 0 else "-")] += 1
                        cuenta["con_hueco"] += int(g > 0)
                        cuenta["ambas_repetidas"] += int(h < a and j < n - b)
    print("Empalmes para", 1 << n, "orígenes de longitud", n)
    print("Signos de los cocientes", sorted(signos.items()))
    for clave in sorted(cuenta):
        print(clave, cuenta[clave])


def continuaciones(n, f):
    # Se fijan los n primeros símbolos y se recorren las 2^f extensiones
    # por sus orígenes, sin invertir el mapa de paridades.
    cuenta = Counter()
    for x in range(1, 2 ** n + 1):
        xs = trayectoria(x, n)
        bits = tuple(y % 2 for y in xs[:-1])
        prolongadas = [trayectoria(x + (t << n), n + f) for t in range(1 << f)]
        for a in range(n - 1):
            p, previo = datos(bits[:a])
            for h, d, izq, der, k, q in piezas(xs, bits, a, n, cuenta):
                if h == n - a:
                    continue
                m = 3 ** p * abs(d)
                clase = (d * previo + 2 ** a * izq) * pow(2 ** n, -1, m) % m
                assert k % m == clase
                clases, futuros = set(), set()
                for t, ys in enumerate(prolongadas):
                    valor, resto = divmod(ys[a + h] - ys[a], 1 << (n - a - h))
                    assert resto == 0 and valor == k + d * 3 ** p * t
                    sufijo = tuple(y % 2 for y in ys[n:-1])
                    r = residuo(sufijo)
                    assert (3 ** q * valor - der - d * r) % (1 << f) == 0
                    clases.add(valor % (m << f))
                    futuros.add(sufijo)
                    cuenta["extensiones"] += 1
                assert len(clases) == len(futuros) == 2 ** f
                assert all(z % m == clase for z in clases)
                cuenta["familias"] += 1
                cuenta["modulo_uno"] += int(m == 1)
    print("Extensiones de", n, "a", n + f)
    for clave in sorted(cuenta):
        print(clave, cuenta[clave])


def negativas(n, tope):
    cuenta = Counter()
    fases = {1, 5, 7, 10, 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}
    referencias = [trayectoria(-a, n) for a in range(tope + 1)]
    for x in range(1, 2 ** n + 1):
        xs = trayectoria(x, n)
        bits = tuple(y % 2 for y in xs[:-1])
        for i in range(1, n):
            # Para ensayar huecos sin hacer un producto de todos los tamaños.
            for fin in sorted({i, n - 1}):
                g, m = fin - i, n - fin
                p, c = datos(bits[i:fin])
                q, _ = datos(bits[:i])
                for a in range(-x % (1 << i), tope + 1, 1 << i):
                    u = (x + a) >> i
                    assert all((xs[t] - referencias[a][t]) % 2 == 0 for t in range(i))
                    for b in range(-xs[fin] % (1 << m), tope + 1, 1 << m):
                        v = (xs[fin] + b) >> m
                        assert all((xs[fin+t] - referencias[b][t]) % 2 == 0 for t in range(m))
                        salto = c + 2 ** g * b + 3 ** p * referencias[a][i]
                        comprobar_terna(u, v, q + p, g + m, salto, cuenta)
                        cuenta["fuera_de_fases"] += int(a not in fases or b not in fases)
                        cuenta["contiguas"] += int(g == 0)
    print("Referencias entre", -tope, "y 0")
    for clave in sorted(cuenta):
        print(clave, cuenta[clave])


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    for nombre in ["longitud", "prefijo", "futuro", "referencias"]:
        p.add_argument("--" + nombre, type=int, required=True)
    args = p.parse_args()
    if min(vars(args).values()) < 1 or args.longitud < 2 or not __debug__:
        p.error("Se requieren parámetros positivos, longitud mínima dos y aserciones activas")
    empalmes(args.longitud)
    continuaciones(args.prefijo, args.futuro)
    negativas(args.longitud, args.referencias)


if __name__ == "__main__":
    principal()
