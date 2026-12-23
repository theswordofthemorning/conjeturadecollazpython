"""Enlaces de 28 bits, dos atajos y reducción de listas cerradas.

--lista recibe restos de padres y --t recibe el parámetro dentro del
primer padre. --antes y --despues construyen un t con exactamente esas
repeticiones. --desde y --hasta reciben enteros y usan la regla fija.
"""
import argparse
from collections import Counter
from functools import lru_cache
from pathlib import Path
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name("CodexBCadenaDeV.py")))
M, PADRES, ORIGEN, INVERSA, PESOS, V, Enlace, huella = (
    BASE[n] for n in ("M", "PADRES", "ORIGEN", "INVERSA", "PESOS", "V", "Enlace", "huella"))
PUERTA = {0: 3455, 1: 1215, 3: 2719, 6: 1983, 7: 1951}
CORTAS = {47871: 14, 53759: 15}


def trazo(x, d):
    bits = []
    for _ in range(d):
        bits.append(x % 2)
        x = (V(x) if x % 2 else x) // 2
    return x, sum(bits), "".join(map(str, bits))


def par(a, b, m, n):
    """Resuelve a + n*u = b + m*v, con 0≤a<n, 0≤b<m."""
    assert 0 <= a < n and 0 <= b < m
    u = (b-a)*pow(n, -1, m) % m
    v, z = divmod(a + n*u - b, m)
    assert z == 0 and 0 <= v < n
    return u, v


@lru_cache(maxsize=32768)
def enlace(r, s, atajos=False):
    if r not in ORIGEN or s not in ORIGEN:
        raise ValueError("Los restos deben pertenecer a la lista de 6800 padres")
    if atajos and s % 9 == 1 and r % 65536 in CORTAS:
        d = CORTAS[r % 65536]
        z, p, _ = trazo(r, d)
        l, h = 27 << (16-d), p-1
        assert (z-V(s)) % l == 0 and 3*M == (l << d) and h == d-5
        u, v = par(z//l, V(s)//l, 1 << d, 3**h)
        return Enlace(u, v, d, h)
    g, p = ORIGEN[r]
    q = PUERTA[s % 9]
    k, j = par(g, q, 4096, 3**(2+p))
    w = trazo(q, 12)[0] + 6561*j
    h = p+7
    assert (w-V(s)) % 27 == 0
    a, v = par(w//27, V(s)//27, 65536, 3**h)
    return Enlace(k+4096*a, v, 28, h)


def construir(lista, atajos=False):
    return BASE["construir"](lista, lambda r, s: enlace(r, s, atajos))


def siguiente(x):
    if x <= 0 or x % M not in ORIGEN:
        return None
    g, _ = BASE["arranque"](x)
    z = trazo(g, 12)[0]
    y, e = divmod(z-1, 3)
    if e or y % M not in ORIGEN or g % 4096 != PUERTA[y % 9]:
        return None
    assert x < y
    return y


def anterior(y):
    if y <= 0 or y % M not in ORIGEN:
        return None
    q = PUERTA[y % 9]
    j, e = divmod(V(y)-trazo(q, 12)[0], 6561)
    if e or j < 0:
        return None
    g = q+4096*j
    socios = []
    for p in PESOS:
        t, c = divmod(g, 3**(p+2))
        r = INVERSA.get((p, c))
        if r is not None:
            socios.append(r+M*t)
    if not socios:
        return None
    x, = socios
    assert siguiente(x) == y
    return x


def recuperar(v, b, h):
    """Decodifica si los datos proceden de una de las dos reglas.

    El filtro de la ventana es necesario. Para datos sin procedencia
    certificada, obtener un candidato no demuestra el encuentro.
    """
    if min(b, h) < 1 or v < 10 or v % 12 != 10:
        return []
    u = ((v+2) << b) // 3**(h+1)
    posibles = []
    for x in range(max(1, u-9), u):
        r = x % M
        if r not in ORIGEN:
            continue
        if u-x >= (5 if r % 65536 == 47867 else 10):
            continue
        if r % 65536 in CORTAS or BASE["arranque"](x)[0] % 4096 in PUERTA.values():
            posibles.append(x)
    assert len(posibles) <= 1
    return posibles


def control(lista, e, n=0, atajos=False, clasico=False):
    t = e.u + (n << e.b)
    inicio = x = lista[0]+M*t
    pasos = 1
    for r, s in zip(lista, lista[1:]):
        a = enlace(r, s, atajos)
        t = a.avanza(t)
        y = s+M*t
        assert x < y and (x*3**a.h < y << a.b)
        if len(lista) <= 128 and a.b == 28:
            assert siguiente(x) == y and anterior(y) == x
        if clasico:
            z = V(x)
            for _ in range(a.b + a.h):
                previo = z
                z = V(z) if z & 1 else z >> 1
                assert z > x
            assert z == V(y) and previo == 2*z
        pasos += a.b + a.h
        x = y
    assert x == lista[-1]+M*(e.v+n*3**e.h) and pasos == e.b+e.h+1
    assert recuperar(V(x), e.b, e.h) == [inicio]
    return inicio, x


def factores(e):
    a, b = 1 << e.b, 3**e.h
    g, c = b-a, a*e.v-b*e.u
    assert g > 0 and c > 0 and a > 2
    return a, b, g, c


def exponente(n, m):
    assert n > 0 and m > 1
    k = 0
    while n % m == 0:
        k += 1
        n //= m
    return k


def lugar(e, antes, despues):
    """El menor parámetro con estos dos números exactos de repeticiones."""
    a, b, g, c = factores(e)
    paso = a**despues * b**antes
    resto = -c*pow(g, -1, paso) % paso
    for i in range(3):
        t = resto + paso*i
        q, d = divmod(g*t+c, paso)
        assert d == 0
        if q % a and q % b:
            return t
    raise ArithmeticError("Se excluyen como máximo dos enteros consecutivos")


def vueltas(e, t):
    """Devuelve la lista de índices de todo el tramo que contiene a t."""
    a, b, g, c = factores(e)
    w = g*t+c
    antes, despues = exponente(w, b), exponente(w, a)
    minimo = w // b**antes * a**antes
    cabecera, resto = divmod(minimo-c, g)
    assert resto == 0 and cabecera >= 0 and cabecera % b != e.v
    indices = [cabecera]
    for _ in range(antes+despues):
        indices.append(e.avanza(indices[-1]))
    assert indices[antes] == t and indices[-1] % a != e.u
    return antes, despues, indices


def muestra(lista, atajos, clasico, t=None, antes=0, despues=0, n=0):
    e = construir(lista, atajos)
    x, y = control(lista, e, n, atajos, clasico)
    if len(lista) <= 128:
        for i in (0, 1, 2, 11):
            control(lista, e, i, atajos, True)
    if len(lista) <= 12:
        print("Padres", *lista)
    else:
        print("Posiciones", len(lista))
    print("Bits iniciales", e.b, "tritos finales", e.h,
          "pasos de C desde el primer impar", e.b+e.h+1)
    for nombre, valor in (("u", e.u), ("v", e.v), ("x", x), ("y", y)):
        if e.b <= 2000:
            print(nombre, valor)
        else:
            print(nombre, "bits", valor.bit_length(), "SHA-256", huella(valor))
    print("Origen recuperado a partir de la última V y los dos exponentes")
    if clasico:
        print("Recorrido clásico completo conforme en la fila", n)
    if t is not None or antes or despues:
        if lista[0] != lista[-1]:
            raise ValueError("La primera y la última etiqueta deben coincidir")
        a, b, g, c = factores(e)
        if t is None:
            t = lugar(e, antes, despues)
        i, j, tramo = vueltas(e, t)
        print("L(t) =", g, "* t +", c, "con A =", a, "y B =", b)
        print("t", t, "L(t)", g*t+c, "hacia atrás", i, "hacia adelante", j)
        for valor in tramo:
            print("Parámetro", valor, "viajero", lista[0]+M*valor)
        for w, z in zip(tramo, tramo[1:]):
            u, v = control(lista, e, (w-e.u)//a, atajos, clasico)
            assert (u, v) == (lista[0]+M*w, lista[0]+M*z)


def revisar():
    for s, q in PUERTA.items():
        z, p, w = trazo(q, 12)
        assert z % 27 == V(s) % 27 and p == 8 and w[-1] == "0"
        print("Clase", s, "q", q, "palabra", w, "salida", z)
    cuenta = Counter(p for _, p in ORIGEN.values())
    metas = Counter(s % 9 for s in PADRES)
    assert cuenta[11] == 2625 and metas == {s: 1360 for s in PUERTA}
    print("Pesos", sorted(cuenta.items()))
    bajas = Counter(CORTAS[r % 65536] for r, (_, p) in ORIGEN.items()
                    if p == 11 and r % 65536 in CORTAS)
    assert bajas == {14: 5, 15: 5}
    total = cuenta[11]*(metas[6]+metas[1])
    raras = sum(bajas.values())*metas[1]
    print("Parejas de 28 bits obligados", total-raras,
          "de 14 bits", bajas[14]*metas[1], "de 15 bits", bajas[15]*metas[1])
    for r in PADRES:
        e = enlace(r, r)
        t = lugar(e, 1, 2)
        assert vueltas(e, t)[:2] == (1, 2)
        x, y = control((r, r), e, 0, False, True)
        assert siguiente(x) == y and anterior(y) == x
    print("Los 6800 enlaces de un padre a sí mismo y sus reducciones son conformes")
    for lista in ([91, 159], [47871, 91], [119295, 91], [27, 327679, 524287, 27]):
        muestra(lista, True, True)
    muestra([159, 159], False, True, antes=1, despues=2)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    grupo = p.add_mutually_exclusive_group()
    grupo.add_argument("--lista", nargs="+", type=int)
    grupo.add_argument("--todos", action="store_true")
    grupo.add_argument("--desde", type=int)
    grupo.add_argument("--hasta", type=int)
    grupo.add_argument("--recuperar", nargs=3, type=int, metavar=("V", "BITS", "TRITOS"))
    p.add_argument("--fila", type=int, default=0)
    p.add_argument("--t", type=int)
    p.add_argument("--antes", type=int, default=0)
    p.add_argument("--despues", type=int, default=0)
    p.add_argument("--limite", type=int, default=12)
    p.add_argument("--atajos", action="store_true")
    p.add_argument("--clasico", action="store_true")
    args = p.parse_args()
    if not __debug__:
        p.error("Ejecutar sin -O para conservar las comprobaciones")
    if min(args.fila, args.t or 0, args.antes, args.despues) < 0 or args.limite < 1:
        p.error("Se esperan enteros no negativos y un límite positivo")
    if args.t is not None and (args.antes or args.despues):
        p.error("Elegir --t o las cantidades de repeticiones")
    if args.t is not None or args.antes or args.despues:
        if not args.lista or args.lista[0] != args.lista[-1]:
            p.error("Las repeticiones requieren --lista y volver al mismo padre")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if args.recuperar:
        print("Candidatos bajo la hipótesis de recorrido válido", recuperar(*args.recuperar))
    elif args.desde is not None or args.hasta is not None:
        if args.atajos:
            p.error("La lectura sin lista emplea la regla fija de 28 bits")
        x, fun = (args.desde, siguiente) if args.desde is not None else (args.hasta, anterior)
        for _ in range(args.limite):
            print("Viajero", x, "padre", x % M)
            x = fun(x)
            if x is None:
                print("Sin otro enlace bajo la regla fija de 28 bits")
                return
        print("Límite de impresión alcanzado")
    elif args.lista or args.todos:
        try:
            muestra(args.lista or PADRES, args.atajos, args.clasico, args.t,
                    args.antes, args.despues, args.fila)
        except ValueError as exc:
            p.error(str(exc))
    else:
        revisar()


if __name__ == "__main__":
    main()
