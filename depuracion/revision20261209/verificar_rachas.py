"""Compara contadores, cilindros de fusión y testigos que interrumpen una pieza."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction

from contar_salidas import por_estados


def prefijo(n, pasos):
    impares = 0
    for _ in range(pasos):
        if n % 2:
            impares += 1
            n = 3*n+1
        n //= 2
    return n, impares


def primeras_llegadas(tope):
    firmas = [(0, 0)]*(tope+1)
    for n in range(2, tope+1):
        x, e, o = n, 0, 0
        while x >= n and e < 2000:
            if x % 2:
                x = 3*x+1
                o += 1
            x //= 2
            e += 1
        assert 0 < x < n
        a, b = firmas[x]
        firmas[n] = (e+a, o+b)
    return firmas



def censar_piezas(firmas, inicio, fin, carga):
    longitudes = []
    longitud = 0
    for e, o in firmas[inicio:fin]:
        if e-2*o == carga:
            longitud += 1
        elif longitud:
            longitudes.append(longitud)
            longitud = 0
    if longitud:
        longitudes.append(longitud)
    # Otra cuenta examina el indicador en ambos lados de cada borde.
    marcas = [e-2*o == carga for e, o in firmas[inicio:fin]]
    izquierdo = [False] + marcas[:-1]
    assert sum(longitudes) == sum(marcas)
    assert len(longitudes) == sum(a and not b for a, b in zip(marcas, izquierdo))
    return sum(longitudes), len(longitudes), max(longitudes, default=0)


def comprobar_deficits(y, t, longitudes):
    periodo = 1 << t
    assert y > periodo and min(longitudes) > 0
    fin = (1065*y+999)//1000
    ancho = fin-y
    firmas = primeras_llegadas(fin+max(longitudes)-2)
    for q in (-12, 0, 12):
        total, piezas, mayor = censar_piezas(firmas, y, fin, q)
        print(f"Carga {q}, ventana [{y}, {fin}): {total} semillas en {piezas} piezas, "
              f"longitud máxima {mayor}.")
    etiquetas = [prefijo(n, t) for n in range(periodo+1)]
    malos = [a != b for a, b in zip(etiquetas, etiquetas[1:])]
    assert periodo-sum(malos) == por_estados(t)[1]
    for longitud in longitudes:
        limite_clases = (longitud-1)*((ancho+periodo-1)//periodo)*sum(malos)
        deficit = sin_fusion = 0
        cargas_perdidas = Counter()
        for n in range(y, fin):
            familia_mala = any(malos[(n+i) % periodo] for i in range(longitud-1))
            iguales = all(firmas[n+i] == firmas[n] for i in range(1, longitud))
            assert iguales or familia_mala
            sin_fusion += familia_mala
            if not iguales:
                deficit += 1
                a, b = firmas[n]
                cargas_perdidas[a-2*b] += 1
        assert sum(cargas_perdidas.values()) == deficit <= sin_fusion <= limite_clases
        print(f"Longitud {longitud}, en {ancho} inicios: {deficit} discrepancias, "
              f"{sin_fusion} familias sin fusión temprana.")


def aproximacion(m):
    # Dos enteros vecinos del logaritmo binario, sin calcular logaritmos.
    mejor = None
    for o in range(1, m+1):
        p = 3**o
        for e in (p.bit_length()-1, p.bit_length()):
            r = Fraction(p, 1 << e)
            candidato = (max(r, 1/r), o, e)
            if mejor is None or candidato < mejor:
                mejor = candidato
    razon, o, e = mejor
    assert razon**m <= 2 and o < e < 2*o
    return o, e


def testigo(y, inicio, longitud):
    b = y.bit_length()-1
    m = b//4
    assert b >= 64 and 24*y <= b*longitud
    assert y <= inicio and inicio+longitud-1 < 2*y
    o, e = aproximacion(m)
    modulo = 1 << e
    k = pow(3**o, -1, 1 << (e-o))
    resto = ((1 << o)*k-1) % modulo
    medio_doble = 2*inicio+longitud
    x = resto+modulo*((medio_doble-2*resto+modulo)//(2*modulo))
    z = (3**o*(x+1)-(1 << o))//modulo
    assert prefijo(x, o) == (3**o*((x+1) >> o)-1, o)
    assert prefijo(x, e) == (z, o)
    assert inicio <= min(x,z) <= max(x,z) < inicio+longitud and x != z
    assert e-2*o < 0 and x > modulo
    return x, z, e, o


def comprobar_doblados():
    firmas = primeras_llegadas((1 << 16)-1)
    conteos, piezas = [], []
    for b in range(16):
        a = Counter()
        p = Counter()
        anterior = None
        for e, o in firmas[1 << b:1 << (b+1)]:
            q = e-2*o
            a[q] += 1
            if q != anterior:
                p[q] += 1
            anterior = q
        conteos.append(a)
        piezas.append(p)
        for j in range(b+1):
            paso = 1 << j
            for q in set(a) | {c+j for c in conteos[b-j]}:
                error = abs(a[q]-paso*conteos[b-j][q-j])
                assert error <= (paso-1)*p[q]
    for j in range(5):
        paso = 1 << j
        for inicio in range(2*paso):
            for longitud in range(3*paso+1):
                multiplos = (inicio+longitud-1)//paso-(inicio-1)//paso
                assert multiplos == sum(x % paso == 0 for x in range(inicio, inicio+longitud))
                assert abs(longitud-paso*multiplos) <= paso-1


def comprobar_piezas():
    for b in (64, 65, 73, 95, 128, 256, 513):
        for y in (1 << b, (1 << b)+17, (1 << (b+1))-1):
            longitud = (24*y+b-1)//b
            for inicio in (y, y+(y-longitud)//2, 2*y-longitud):
                testigo(y, inicio, longitud)
    assert aproximacion(16) == (12, 19)
    # El mismo prefijo en tamaño pequeño permite recorrer las primeras llegadas.
    o, e = 12, 19
    x = (1 << o)*pow(3**o, -1, 1 << (e-o)) - 1 + (1 << e)
    z, cuenta = prefijo(x, e)
    firmas = primeras_llegadas(max(x, z))
    a, b = firmas[x]
    c, d = firmas[z]
    assert cuenta == o and (a-c, b-d) == (e,o) and (a-2*b)-(c-2*d) == -5
    print(f"Testigo completo: {x} llega a {z} con diferencia de carga −5.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--inicio", type=int, default=1 << 17)
    parser.add_argument("--pasos", type=int, default=12)
    parser.add_argument("--longitudes", nargs="+", type=int, default=[1, 2, 3, 4, 8, 16])
    args = parser.parse_args()
    if not (0 <= args.pasos <= 18 and (1 << args.pasos) < args.inicio <= 1 << 21
            and all(1 <= l <= 64 for l in args.longitudes)):
        parser.error("Use hasta 18 pasos, 2^pasos < inicio ≤ 2^21 y longitudes entre 1 y 64.")
    comprobar_deficits(args.inicio, args.pasos, args.longitudes)
    comprobar_piezas()
    comprobar_doblados()
