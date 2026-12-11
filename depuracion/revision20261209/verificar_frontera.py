"""Certificado entero de 18 celdas y testigos ordinarios de carga negativa."""

from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache

POTENCIAL = dict(zip((i for i in range(27) if i % 3), (
    0, -160, 159, 28, 320, -1, -132, -33, -238,
    160, 188, -320, 127, -292, -160, 287, 447, -398,
)))


def hijos(x):
    for e in range(1, 7):
        numerador = (x << e) - 1
        if numerador % 3 == 0 and numerador % 9:
            yield e, numerador // 3


def certificado():
    cotas = []
    for s, valor in POTENCIAL.items():
        total = 0
        for x in (s, s+27, s+54):
            costes = sorted(160*e + POTENCIAL[y % 27] for e, y in hijos(x))
            assert len(costes) == 2
            total += 999*costes[0] + costes[1]
        cotas.append(Fraction(total-3000*valor, 3000*160))
    assert min(cotas) == Fraction(477839, 240000)
    assert max(cotas) == Fraction(479603, 240000) < 2
    return max(cotas)


@lru_cache(maxsize=None)
def bloque(residuo, pasos):
    if pasos == 0:
        return 0, ()
    opciones = []
    for e, y in hijos(residuo):
        coste, palabra = bloque(y % 3**pasos, pasos-1)
        opciones.append((e+coste, (e,)+palabra))
    return min(opciones)


def comprobar_ordinario(x, divisiones, impares):
    e = o = 0
    while x > 1 and e+o <= divisiones+impares:
        if x % 2:
            x = 3*x+1
            o += 1
        else:
            x //= 2
            e += 1
    assert (x, e, o) == (1, divisiones, impares)


def testigos(objetivo, profundidad, max_bloques):
    x, e, o = 5, 4, 1
    for _ in range(max_bloques):
        _, palabra = bloque(x % 3**(profundidad+1), profundidad)
        for a in palabra:
            y = ((x << a)-1)//3
            assert y > 1 and y % 2 and y % 3 and 3*y+1 == x << a
            x, e, o = y, e+a, o+1
            if e-2*o <= -objetivo:
                assert e-2*o == -objetivo
                comprobar_ordinario(x, e, o)
                return x, e, o
    raise RuntimeError("La búsqueda acotada no alcanzó la carga solicitada.")


def imponer_clases(x, carga_x, q, b, r2, a, r3):
    # El corte puede ser par: la última división se detiene en x.
    assert x > 1 and x % 3 and b >= 0 and a >= 0
    base = r2 % (1 << b)
    imagen, o = base, 0
    for _ in range(b):
        if imagen % 2:
            imagen = 3*imagen+1
            o += 1
        imagen //= 2
    modulo = 3**a
    t = ((r3-base)*pow(1 << b, -1, modulo)) % modulo
    u = imagen+3**o*t
    potencia = a+o+2
    s = q-b+2*o-carga_x+4
    periodo = 2*3**(potencia-1)
    assert s > periodo, "Carga inicial insuficientemente negativa para esta garantía."
    objetivo = ((x << s)-3-9*u) % 3**potencia
    residuo = 1
    for f in range(1, periodo+1):
        residuo = 2*residuo % 3**potencia
        if residuo == objetivo:
            break
    assert residuo == objetivo and f < s
    e = s-f
    w = ((x << e)-1)//3
    v = ((w << f)-1)//3
    assert w > 1 and v > 1
    assert 3*w+1 == x << e and 3*v+1 == w << f
    assert v % 3**(a+o) == u % 3**(a+o)
    n = base+(1 << b)*((v-imagen)//3**o)
    assert n % (1 << b) == base and n % modulo == r3 % modulo
    return n, b+s, o+2


def cota_cola(k):
    r = Fraction(199, 200)
    assert 2*871**5 > 1000**5 and 4*1119**5 > 7*1000**5
    assert Fraction(871+1119, 2000) == r
    corte = 3 << k
    return (Fraction(2, corte//2-2) + Fraction(corte, corte-2) *
            (Fraction(2*(k+1), corte) + Fraction(47, 60)*r**k/(1-r)))


def verificar(objetivo, profundidad, max_bloques):
    assert cota_cola(2048) < Fraction(1, 100)
    for z in (1, 2, 5, 8, 196609, 250817):
        for j in range(7, 19):
            v = z << j
            if v % 9 not in (4, 7):
                continue
            y = (v-1)//3
            assert y % 2 and y % 3 and 3*y+1 == v
            assert Fraction(1 << j, 3*y) == (1+Fraction(1, 3*y))/z

    print(f"Deriva media estacionaria acotada por {certificado()} < 2.")
    for n in range(1, 2500):
        x, e, o = n, 0, 0
        producto = Fraction(1)
        while x > 1 and e < 2000:
            if x % 2:
                producto *= Fraction(3*x+1, 3*x)
                x = 3*x+1
                o += 1
            x //= 2
            e += 1
        assert x == 1 and producto == Fraction(1 << e, 3**o*n) <= o+1
        comprobar_ordinario(n, e, o)
        comprobar_ordinario(2*n, e+1, o)
    n, e, o = testigos(objetivo, profundidad, max_bloques)
    print(f"Testigo de carga {e-2*o}: {n.bit_length()} bits, E={e}, O={o}.")
    print(f"Sus doblados realizan todas las cargas enteras desde {-objetivo}.")
    if objetivo >= 24:
        elegible, d, h = imponer_clases(n, e-2*o, -objetivo+24, 0, 0, 1, 2)
        assert elegible % 6 == 5 and (e+d)-2*(o+h) == -objetivo+24
        comprobar_ordinario(elegible, e+d, o+h)
        print(f"Testigo impar congruente con 2 mod 3, de carga {-objetivo+24}.")
    if objetivo >= 500:
        for q in (-objetivo+500, 0, 3):
            for r2 in range(4):
                for r3 in range(9):
                    nuevo, d, h = imponer_clases(n, e-2*o, q, 2, r2, 2, r3)
                    assert (e+d)-2*(o+h) == q
                    comprobar_ordinario(nuevo, e+d, o+h)
        print("Dos inversas y un prefijo confirman 108 primeras llegadas en clases módulo 36.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--objetivo", type=int, default=1024)
    parser.add_argument("--profundidad", type=int, choices=range(1, 11), default=8)
    parser.add_argument("--max-bloques", type=int, default=12000)
    args = parser.parse_args()
    if min(args.objetivo, args.max_bloques) < 1:
        parser.error("El objetivo y el máximo de bloques deben ser positivos.")
    verificar(args.objetivo, args.profundidad, args.max_bloques)
