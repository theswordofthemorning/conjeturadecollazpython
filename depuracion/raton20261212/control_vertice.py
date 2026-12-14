"""Construir progresiones de exponentes y verificar cada vértice por dos vías."""

import argparse
from dirigir_siete import dirigir, iterar
from retirar_fases import avanzar


def logaritmo(w, h):
    """Único n módulo 2^(h-3) con 9^n congruente a w módulo 2^h."""
    assert h >= 3 and w % 8 == 1
    n = 0
    potencia = 1
    giro = 9
    modulo = 1 << h
    for i in range(h-3):
        if (potencia-w) % (1 << (i+4)):
            n += 1 << i
            potencia = potencia*giro % modulo
        assert (potencia-w) % (1 << (i+4)) == 0
        giro = giro*giro % modulo
    assert pow(9, n, modulo) == w % modulo and giro == 1
    return n


def rama(w, i, es_salto):
    # Posición inicial, pasos de T adicionales, exponente ternario de la pendiente.
    if es_salto:
        x = (27*w << 54)-16180
        return 9**i*x+(9**i-1)//4, 54, 3+2*i
    return 3**(32+i)*w-1, 0, 32+i


def salida(w, h, i, es_salto):
    x, pasos, peso = rama(w, i, es_salto)
    a, s = iterar(x, h+pasos)
    return a, peso+s


def unir(w, h, i, es_salto):
    a, p = salida(w, h, i, es_salto)
    b, q = salida(w, h, i+1, es_salto)
    valor, largo, _, _, _ = dirigir(a, b, 3**p, 3**q)
    w += valor << h
    h += largo
    assert salida(w, h, i, es_salto) == salida(w, h, i+1, es_salto)
    return w, h


def verificar(w, h, d, j, copias):
    # Traslado exacto con variable w+2^h q. Las cuentas de impares determinan
    # las pendientes. Se contrastan además puntos concretos con otro mapa.
    a, s = salida(w, h, 0, False)
    for es_salto, limite in ((False, d), (True, j)):
        for i in range(limite+1):
            assert salida(w, h, i, es_salto) == (a, s)
    for q in copias:
        wq = w+(q << h)
        esperado = a+3**s*q
        y = (27*wq << 54)-16180
        assert y % 27 == 20
        for _ in range(j+1):
            assert avanzar(y, h+54) == esperado
            y = 9*y+2
        for b in range(32, 33+d):
            assert avanzar(3**b*wq-1, h) == esperado
            assert avanzar((wq << b)-1, b+h) == esperado
            assert avanzar((27*wq << (b+4))-88, b+4+h) == esperado
    return a, s


def bloque(n, m, d, j, copias):
    h = m+3
    w = pow(9, n, 1 << h)
    tiempos = [h]
    for es_salto, cantidad in ((False, d), (True, j)):
        for i in range(cantidad):
            w, h = unir(w, h, i, es_salto)
            tiempos.append(h)
    a, s = verificar(w, h, d, j, copias)
    indice = logaritmo(w, h)
    periodo = 1 << (h-3)
    assert indice % (1 << m) == n % (1 << m)
    assert 0 < w < 1 << h
    for t in copias:
        assert pow(9, indice+t*periodo, 1 << h) == w
    print("n m D J", n, m, d, j)
    print("Tiempos desde Z", tiempos)
    print("h, w, j inicial, exponente del período", h, w, indice, h-3)
    print("Vértice a+3^s q, a y s", a, s)


def altura(k):
    # Se fuerza B=2^(k-2) mod 2^(k-1) y se trabaja con 3^(B-4).
    h = k+1
    b = 1 << (k-2)
    w = pow(3, b-4, 1 << h)
    a, p = iterar(w-1, h)
    y, q = iterar(81*w-1, h)
    digito, l, _, _, _ = dirigir(a, y, 3**p, 3**(q+4))
    w += digito << h
    h += l
    assert h <= 23*k+139
    a, p = iterar(w-1, h)
    y, q = iterar(81*w-1, h)
    assert (a, p) == (y, q+4)
    n = logaritmo(w, h)
    exponente = 4+2*n
    assert exponente % (2*b) == b
    assert pow(3, exponente-4, 1 << h) == w
    if k > 13:
        assert h > k+(k-13+1)//2+1
    print("K, plazo, periodo en bits de B, B inicial", k, h, h-2, exponente)


def calculo_fichas(tope):
    # Recorre todos los d pares relevantes. La nueva necesidad limita d a K-1.
    pares = []
    for k in range(3, tope+1):
        for d in range(2, k, 2):
            a = pow(3, -d, 1 << k)-1
            r, resto = divmod(3**d*(a+1)-1, 1 << k)
            assert resto == 0
            if iterar(a, k) == (3*r+1, d+1):
                pares.append((k, d))
    assert len(pares) == len({d for _, d in pares})
    print("Fichas pares hasta", tope, pares)
    return pares


def tecnica(pares):
    # Una misma ficha fuerza la posición para cualquier altura superior.
    total = 0
    for k, d in pares:
        for s in range(13):
            h = k+s
            u = (s+1)//2+1
            # Se escoge un exponente de altura exacta h. Sólo hacen falta
            # los primeros h+u bits de 3^(B-d) y su traslado de pendiente.
            b = 1 << (h-2)
            w = pow(3, b-d, 1 << (h+u))
            z, resto = divmod(3**d*w-1, 1 << h)
            assert resto == 0 and z % 2 == 1
            a, p = iterar(w-1, h)
            assert (a, p) == (3**u*z+1+s % 2, d+u)
            if s:
                assert avanzar(a, u) != avanzar(z, u)
            else:
                assert avanzar(a, 1) == avanzar(z, 1)
            total += 1
    print("Identidades de altura cotejadas", total)


def cortos(tope):
    total = 0
    for b in range(2, tope+1, 2):
        a = 3**b-1
        k = (a & -a).bit_length()-1
        if b <= 3*k:
            continue
        x = {avanzar(a, i) for i in range(k+2)}
        for d in range(2, b):
            w = pow(3, -d, 1 << k)
            r = (3**d*w-1) >> k
            ficha = iterar(w-1, k) == (3*r+1, d+1)
            cruce = not x.isdisjoint(avanzar(3**(b-d)-1, i) for i in range(k+2))
            assert ficha == cruce
            total += 1
    print("Equivalencias con los dos relojes, hasta B", tope, total)


def main():
    p = argparse.ArgumentParser()
    for campo in ("n", "m", "bloque", "saltos", "fichas", "cortos"):
        p.add_argument("--"+campo, required=True, type=int)
    for campo in ("alturas", "copias"):
        p.add_argument("--"+campo, required=True, nargs="+", type=int)
    a = p.parse_args()
    if min(a.n, a.m, a.bloque, a.saltos, a.cortos, a.fichas, *a.copias) < 0 or min(a.alturas) < 5:
        p.error("Parámetros no negativos y alturas desde cinco.")
    pares = calculo_fichas(a.fichas)
    tecnica(pares)
    cortos(a.cortos)
    for k in a.alturas:
        altura(k)
    bloque(a.n, a.m, a.bloque, a.saltos, a.copias)


if __name__ == "__main__":
    main()
