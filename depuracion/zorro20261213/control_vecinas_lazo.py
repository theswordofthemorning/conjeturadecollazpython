"""Contraste de las hojas, los precios y las bandas sin importar los generadores."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path


BASE = Path(__file__).resolve().parent


def paso(z, i):
    return (4*z-1, (z+1)/4, (3*z+1)/4, (4*z-1)/3, 2*z/3,
            3*z/2, 2*z, 3*z, z/2, z/3)[int(i)]


def hojas(m, r, sube=False):
    archivo = "bandas" if sube else "caminos"
    filas = (BASE / f"{archivo}_lazos_20261217.txt").read_text().splitlines()
    vistas = set()
    consultas = []
    largo = mayor = 0
    for fila in filas:
        *clase, x, y, ruta = fila.split()
        if not sube and list(map(int, clase)) != [m, r]:
            continue
        a, b = int(x), int(y)
        assert (a, b) not in vistas
        vistas.add((a, b))
        largo += len(ruta)
        # Reconstruir cada afín a partir de sus valores en 0 y 1.
        u, v = Fraction(b), Fraction(a+b)
        for i in ruta:
            p, s = paso(u, i), paso(v, i)
            assert 0 < p < s and p.denominator == s.denominator == 1
            if int(i) >= 6:
                l, h = min(p, u), min(s, v)
                assert l % m == h % m == r
                consultas.extend((l/b, (h-l)/a))
            mayor = max(mayor, 2*p/b, 2*(s-p)/a)
            u, v = p, s
        if sube:
            assert (u, v) == (2*b, 2*(a+b))
        else:
            assert v-u <= a and (u < b or u == b == 1 and v-u < a)
    if sube:
        assert min(consultas) >= 2 and max(consultas) <= 384 and mayor <= 2304
    elif m == 24:
        assert 2*max(consultas) <= 517 and mayor <= 1551
    pendientes = [(m, r)] if sube else [(m, b) for b in range(1, m+1)]
    modulo = max(a for a, _ in vistas)
    print(archivo, m, r, len(vistas), modulo, largo, len(consultas)//2,
          min(consultas), max(consultas), mayor)
    while pendientes:
        a, b = pendientes.pop()
        if (a, b) in vistas:
            vistas.remove((a, b))
        else:
            assert a < modulo
            pendientes.extend([(2*a, b), (2*a, a+b)])
    assert not vistas


def t(x):
    return (3*x+1)//2 if x % 2 else x//2


def marcas(x, plazo):
    resultado = []
    for j in range(plazo+1):
        if x == 1:
            return resultado
        if j >= 2 and x % 27 == 20:
            resultado.append(24*(x//27)+17)
        x = t(x)
    raise ArithmeticError(f"No se llegó a uno en {plazo} pasos")


def precios(q, plazo):
    s = 4*q-1
    x, y = s-1, s
    for j in range(1, 6):
        x, y = t(x), t(y)
        assert (y < s) == (j == 5)
        if j == 4:
            assert x == 3*(q//4)+2 and y == 27*(q//4)+20
    assert 8*x+1 == 3*q and y == 9*x+1
    izq, der = marcas(s-1, plazo), marcas(s, plazo)
    while izq and der and izq[-1] == der[-1]:
        izq.pop()
        der.pop()
    assert set(izq).isdisjoint(der)
    coste = max([s] + izq + der)
    assert coste >= 6*q-1
    return coste


def bajadas(x):
    if x % 2 == 0:
        yield x//2
    if x > 1 and x % 4 == 1:
        yield (3*x+1)//4
    if x % 3 == 2:
        yield (2*x-1)//3
    if x > 1 and x % 2:
        v, f = x+1, 1
        while v % 2 == 0:
            v //= 2
            f *= 3
        if f*v % 4 == 1:
            yield x//2


def red(limite, plazo):
    padres = list(range(limite+1))

    def minimo(x):
        while padres[x] != x:
            padres[x] = padres[padres[x]]
            x = padres[x]
        return x

    eventos = {}
    casos = juntos = 0
    for q in range(11, (limite+1)//6+1, 8):
        if q % 72 not in (11, 59) and q % 24 != 19:
            continue
        s = 4*q-1
        coste = precios(q, plazo)
        casos += 1
        juntos += coste <= limite
        for techo, par in ((6*q-1, False), (min(coste, limite+1), True)):
            eventos.setdefault(techo-1, []).append((s, par, False))
            if techo <= limite:
                eventos.setdefault(techo, []).append((s, par, True))
    for x in range(1, limite+1):
        for y in bajadas(x):
            a, b = minimo(x), minimo(y)
            padres[max(a, b)] = min(a, b)
        for s, par, esperado in eventos.get(x, ()):
            resultado = minimo(s) == minimo(s-1) if par else minimo(s) < s
            assert resultado == esperado, (x, s, par)
    print("Red directa, M, pares, J≤M, comparaciones", limite, casos, juntos,
          sum(map(len, eventos.values())))


def banda(y, plazo):
    techo = 2304*y
    qs = range(y+(19-y) % 24, 384*y+1, 24)
    peores = []
    separados = inmediatos = 0
    for q in qs:
        j = precios(q, plazo)
        separados += j > techo
        inmediatos += j == 6*q-1
        peores.append((Fraction(j, 6*q-1), q, j))
    # Si se llega a 1, el detector identifica la componente por la primera marca.
    x = (1536*y)//517-1
    indices = {next((c for c in marcas(i, plazo) if c > techo), 0)
               for i in range(1, x+1)}
    assert 0 in indices and len(indices)-1 <= separados
    _, q, j = max(peores)
    print(y, x, techo, len(qs), inmediatos, separados, len(indices)-1, q, 6*q-1, j)


def ejemplo(q, plazo):
    if q % 72 not in (11, 59) and q % 24 != 19:
        raise ValueError("Elegir q en una de las tres filas")
    j = precios(q, plazo)
    s = 4*q-1
    izquierdo, derecho = [s-1], [s]
    for orbita in (izquierdo, derecho):
        while orbita[-1] != 1:
            orbita.append(t(orbita[-1]))
    sitios = set(derecho)
    sitio = next(x for x in izquierdo if x in sitios)
    print("q, vecinos, H, J, primera intersección, relojes", q, s-1, s,
          6*q-1, j, sitio, izquierdo.index(sitio), derecho.index(sitio))
    for nombre, orbita in (("izquierda", izquierdo), ("derecha", derecho)):
        for fecha, z in enumerate(orbita):
            if fecha >= 2 and z % 27 == 20 and 24*(z//27)+17 == j:
                print("marca de precio J, lado, fecha, n, sitio", nombre, fecha, z//27, z)


def progresiones(n, plazo):
    for i in range(n):
        q = 768*i+403
        assert precios(q, plazo) == 6*q-1
    print("Rápidas", n)
    print("k, q inicial, H, cota de J, J observado, casos")
    for k in range(1, 9):
        for i in range(n):
            a = 64**k*(36*i+1)
            q = (64*a-7)//3
            cota = 2*729**k*(36*i+1)-1
            j = precios(q, plazo)
            assert q % 24 == 19 and j >= cota
            if not i:
                print(k, q, 6*q-1, cota, j, n)


def sincronas(n):
    for k in range(1, n+1):
        for resto, clase in ((4, 11), (40, 59), (28, 19)):
            v = (49*pow(729, -k, 256)) % 256
            while 64**k*v % 108 != resto:
                v += 256
                assert v < 6912
            a, z = 64**k*v, 729**k*v
            q = (64*a-7)//3
            assert q % 72 == clase and z % 256 == 49
            x, y = 4*q-2, 4*q-1
            izq = der = 0
            for _ in range(6*k+16):
                assert x != y and max(x, y) <= max(9*q-1, 27*z-1)
                izq += x % 2
                der += y % 2
                x, y = t(x), t(y)
            assert x == y == 243*(z//256)+47 and izq == der == 6*k+6
            if k == 2:
                print("k=2, clase, v, q, H, cota J, fecha, sitio", clase, v, q,
                      6*q-1, 2*z-1, 6*k+16, x)
    print("Encuentros con el mismo reloj y peso", 3*n)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--techo", type=int, required=True)
    parser.add_argument("--bandas", nargs="+", type=int, required=True)
    parser.add_argument("--casos", type=int, required=True)
    parser.add_argument("--plazo", type=int, required=True)
    parser.add_argument("--ejemplos", nargs="+", type=int, default=[])
    args = parser.parse_args()
    if not __debug__ or min(args.techo, args.plazo, args.casos, *args.bandas) < 1:
        parser.error("Usar Python sin -O y parámetros positivos")
    print("tabla, m, r, hojas, módulo, pasos, consultas, mín y máx consulta, máx 2p")
    for clase in [(72, 11), (72, 59), (24, 19)]:
        hojas(*clase)
    hojas(24, 19, True)
    red(args.techo, args.plazo)
    progresiones(args.casos, args.plazo)
    sincronas(args.casos)
    print("Y, X, M, pares, J=H, J>M, N, q de mayor J/H, H, J")
    for y in args.bandas:
        banda(y, args.plazo)
    for q in args.ejemplos:
        ejemplo(q, args.plazo)
