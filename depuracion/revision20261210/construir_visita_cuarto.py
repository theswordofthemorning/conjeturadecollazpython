"""Construye una clase binaria donde el cuarto vecino alcanza al candidato."""
import argparse


def paso(n):
    return (3*n+1)//2 if n % 2 else n//2


def etiqueta(n, plazo):
    impares = 0
    for _ in range(plazo):
        impares += n % 2
        n = paso(n)
    return n, impares


def valoracion(n):
    return (n & -n).bit_length()-1


def construir(t, sector, bits_previos=0, resto_previo=0):
    if bits_previos < 0 or not 0 <= resto_previo < 2**bits_previos:
        raise ValueError("El resto previo debe caber en la longitud indicada.")
    comienzo = t+3+bits_previos
    j = comienzo
    u = next(u for u in (1, 3, 5, 7) if 3**(t-2)*u % 8 == sector) + 8*resto_previo
    m = 2**t*u-1
    x, s = etiqueta(m-4, j)
    y, q = etiqueta(m, j)
    sitio = m
    peso = 0
    margen = True
    for k in range(1, j+1):
        peso += sitio % 2
        sitio = paso(sitio)
        margen &= 3**peso >= 2**k

    def imponer(en_cuarto, resto, largo):
        # Aumentar m en 2^j traslada los sitios en 3^s y 3^q.
        nonlocal m, j, x, y, s, q, margen
        sitio, peso = (x, s) if en_cuarto else (y, q)
        modulo = 2**largo
        k = ((resto-sitio)*pow(3**peso, -1, modulo)) % modulo
        m += k << j
        x += k * 3**s
        y += k * 3**q
        for _ in range(largo):
            s += x % 2
            q += y % 2
            x, y = paso(x), paso(y)
            j += 1
            margen &= 3**q >= 2**j

    ventaja = abs(q-s)
    cuarto_inferior = s <= q
    while q != s:
        potencia = 3**abs(q-s)
        d = y-potencia*x if cuarto_inferior else x-potencia*y
        z = d-(potencia-1)
        e = valoracion(potencia-1)
        if z == 0 or valoracion(z) > e+2:
            imponer(cuarto_inferior, 3, 2)  # Dos salidas impares comunes.
            imponer(cuarto_inferior, 0, 1)
            espera = e-1
        else:
            espera = valoracion(z)
        if espera:
            imponer(cuarto_inferior, -1, espera)
        assert x % 2 != y % 2
        imponer(cuarto_inferior, 1, 1)  # Impar del que lleva menos peso.
    iguales = j
    distancia = abs(y-x)
    assert iguales-comienzo <= 6*ventaja
    while abs(y-x) > 1:
        previo = abs(y-x)
        if previo % 2 == 0:
            imponer(x < y, 0, 1)
        else:
            imponer(x < y, 1 if previo % 4 == 1 else 2, 2)
        assert s == q and abs(y-x) < previo
    if x != y:
        imponer(x < y, 4, 3)
    assert x == y and s == q
    if t >= 420 and bits_previos == 0:
        assert margen and j-(t+3) <= 21*t
    return m, j, q, iguales, distancia, margen


def verificar(m, j, q, t):
    # Representante mínimo y primer traslado, por órbitas físicas desde cero.
    for candidato in (m, m+2**j):
        x, y = candidato-4, candidato
        s = v = 0
        for _ in range(j):
            s += x % 2
            v += y % 2
            x, y = paso(x), paso(y)
            if t >= 420:
                assert y >= candidato
        assert x == y and s == v == q


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rampas", required=True, type=int, nargs="+")
    args = p.parse_args()
    for t in args.rampas:
        if t < 3:
            p.error("Este cotejo requiere t ≥ 3.")
        for sector in (3, 7):
            m, j, q, iguales, distancia, margen = construir(t, sector)
            verificar(m, j, q, t)
            print(f"t={t} sector={sector} igualdad de pesos={iguales} "
                  f"encuentro={j} impares={q} bits de distancia={distancia.bit_length()} "
                  f"pendiente siempre ≥1 hasta la cita={margen}")
