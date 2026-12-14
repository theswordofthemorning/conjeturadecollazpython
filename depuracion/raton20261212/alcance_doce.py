"""Ventanas crecientes con presupuesto a+6. Conteos enteros para ALCANCE_DOCE.md."""

import argparse
from collections import Counter
from fractions import Fraction
from math import comb

from cotejar_puente import avanzar_estado
from cotejar_tres_unos import caminar, paso


def plazo(d):
    """Último r con 2^(-d) (3/2)^max(0,r-d-6) < (8/9)^6."""
    g = 0
    while 9**6 * 3**(g+1) < 8**6 * 2**(d+g+1):
        g += 1
    assert 9**6 * 3**g < 8**6 * 2**(d+g)
    assert d + g + 6 < 3*d + 6
    return d + g + 6


def masa_exacta(d, r):
    """Test de dos contadores por estados firmados, descartando alturas inalcanzables."""
    estados = {(d, 3**d-1): 1}
    for k in range(1, r+1):
        proximos = Counter()
        for (nivel, c), numero in estados.items():
            for bit in ((0,) if k == 1 else (0, 1)):
                par = avanzar_estado(nivel, c, bit)
                if par[0] <= r-k:
                    proximos[par] += numero
        estados = proximos
    return Fraction(estados[0, 0], 2**(r-1))


def clases(d, r):
    """Otro conteo. Levantar w impar y las dos órbitas físicas sin intercambiarlas."""
    def recorrer(k, w, x, y, s, p):
        if x == y and s == p:
            yield k, 3**d * w % 2**k
            return
        if abs(s-p) > r-k or k >= r:
            return
        for bit in range(2):
            a = x + bit * 3**s
            b = y + bit * 3**p
            yield from recorrer(k+1, w + bit*2**k, paso(a), paso(b),
                                s+a%2, p+b%2)

    # w=1 módulo 2. Los dos primeros pasos son pares.
    yield from recorrer(1, 1, 0, (3**d-1)//2, 0, d)


def union_inicial(hasta):
    union = set()
    for d in range(2, hasta+1):
        r = plazo(d)
        nuevas = list(clases(d, r))
        assert sum(Fraction(1, 2**(k-1)) for k, _ in nuevas) == masa_exacta(d, r)
        total = sorted([*union, *nuevas])
        union = set()
        for k, q in total:
            if not any((i, q % 2**i) in union for i in range(1, k+1)):
                union.add((k, q))
        masa = sum(Fraction(1, 2**(k-1)) for k, _ in union)
        print(f"Unión d=2..{d}, L={r}, hojas={len(union)}, masa={masa}")
    return masa


def superior_modular(bits, primero, ultimo):
    """Maximizar sobre la cifra adicional ANTES de ramificar por el bit libre."""
    modulo = 2**bits
    finales = {plazo(d)-1: d for d in range(primero, ultimo+1)}
    assert len(finales) == ultimo-primero+1
    maximo = max(finales)
    posiciones = (maximo+3)*modulo
    transiciones = []
    for i in range((maximo+1)*modulo):
        nivel, c = divmod(i, modulo)
        indices = []
        for suma in (c, c+modulo):
            for bit in range(2):
                n, v = avanzar_estado(nivel, suma, bit)
                indices.append(n*modulo + v%modulo)
        transiciones.append(tuple(indices))
    cuenta = [0]*posiciones
    cuenta[0] = 1
    cotas = {}
    for k in range(1, maximo+1):
        siguiente = [0]*posiciones
        for i in range((k+1)*modulo):
            u, v, w, z = transiciones[i]
            siguiente[i] = max(cuenta[u]+cuenta[v], cuenta[w]+cuenta[z])
        cuenta = siguiente
        if k in finales:
            d = finales[k]
            nivel, c = avanzar_estado(d, 3**d-1, 0)
            cotas[d] = Fraction(cuenta[nivel*modulo + c%modulo], 2**k)
    return cotas


def reflexion(d):
    n = plazo(d)-1
    favorables = sum(comb(n, i)*(1 if 2*i-n == d else 2)
                     for i in range((n+d+1)//2, n+1))
    return Fraction(favorables, 2**n)


def resto_infinito(primero):
    razon = Fraction(2, 3)*Fraction(13, 12)**3
    return 2*Fraction(13, 12)**6 * razon**primero / (1-razon)


def contraste_directo(r):
    # Barrido de Q impares. Se cuentan sólo los d alcanzables dentro de r.
    admitidos = 0
    for q in range(1, 2**r, 2):
        for d in range(2, r):
            k = min(r, plazo(d))
            w = q*pow(3, -d, 2**k) % 2**k
            x, s = caminar(w-1, k)
            y, p = caminar(3**d*w-1, k)
            if (x, s) == (y, p+d):
                admitidos += 1
                break
    union = set()
    for d in range(2, r):
        for k, q in clases(d, min(r, plazo(d))):
            union.update(range(q, 2**r, 2**k))
    assert len(union) == admitidos
    print(f"R={r}: {admitidos}/{2**(r-1)} en dos recuentos")


def contraste_fisico(r):
    """Construir orígenes positivos en la frontera lineal y comprobar llegadas reales."""
    from salida_doce import llegadas
    a = 10*r + 30
    modulo = 2**(a+r)
    divisor = 3**(a+12)
    inverso = pow(3, -a, 2**r)
    escala = pow(9**6 * divisor, -1, modulo)
    total = tocados = 0
    ventanas = [par for d in range(2, r) for par in clases(d, min(r, plazo(d)))]
    for resto in range(1, 2**r, 2):
        # Todos los restos hasta diez bits y una muestra sistemática en las demás longitudes.
        if r > 10 and (resto//2 * 1291) % 2**(r-1) >= 128:
            continue
        q = resto * inverso % 2**r
        u = (2**a*q-1594319)*escala % modulo * divisor
        assert u >= 2**21
        x = 786427 + 8**6*u
        y = 1594319 + 9**6*u
        assert y % 2**a == 0
        Q = 3**a * (y // 2**a)
        assert Q % 2**r == resto
        sitio = Q-1
        detectado = None
        for i in range(1, r+1):
            sitio = paso(sitio)
            if llegadas(sitio, x, a+6)[0]:
                detectado = i
                break
        previsto = min((k for k, c in ventanas
                        if resto % 2**k == c), default=None)
        assert previsto == detectado, (r, resto, previsto, detectado)
        total += 1
        tocados += int(detectado is not None)
    print(f"Físico R={r} a={a}, primeros sitios contrastados={total}, éxitos={tocados}")


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--bits", type=int, required=True, choices=range(1, 12))
    argumentos.add_argument("--contraste", type=int, required=True, choices=range(8, 19))
    opciones = argumentos.parse_args()
    if not __debug__:
        raise ValueError("Se requieren las aserciones de Python")
    for r in range(8, opciones.contraste+1):
        contraste_directo(r)
    for r in sorted({9, 10, opciones.contraste}):
        contraste_fisico(r)
    inferior = union_inicial(6)
    medios = {d: masa_exacta(d, plazo(d)) for d in range(7, 11)}
    modulares = superior_modular(opciones.bits, 7, 43)
    for d, valor in medios.items():
        assert valor <= modulares[d] <= 1
        print(f"d={d}, L={plazo(d)}, masa exacta {valor}, techo modular {modulares[d]}")
    # Contrastar los máximos contra más libertad al ocultar una cifra.
    if opciones.bits > 1:
        menos = superior_modular(opciones.bits-1, 7, 43)
        assert all(modulares[d] <= menos[d] for d in modulares)
    grupos = [
        ("unión 2..6", inferior),
        ("suma 7..10", sum(medios.values())),
        ("módulo 11..43", sum(modulares[d] for d in range(11, 44))),
        ("reflexión 44..139", sum(reflexion(d) for d in range(44, 140))),
        ("geométrica desde 140", resto_infinito(140)),
    ]
    escala = 10**10
    for nombre, valor in grupos:
        print(nombre, "techo con denominador 10^10", -(-valor * escala // 1))
    superior = sum(v for _, v in grupos)
    print(f"Cotas exteriores: {inferior*escala//1}/{escala} a {-(-superior*escala//1)}/{escala}")
    if opciones.bits == 10:
        assert Fraction(5, 100) < inferior <= superior < Fraction(6, 100)


if __name__ == "__main__":
    ejecutar()
