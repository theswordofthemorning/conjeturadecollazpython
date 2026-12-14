"""Construcción binaria y cotejo físico en la fase −7 del Ratón."""

import argparse


def atajo(n):
    return n//2 if n%2 == 0 else (3*n+1)//2


def iterar(n, pasos):
    impares = 0
    for _ in range(pasos):
        impares += n%2
        n = atajo(n)
    return n, impares


def inicio(A, h, residuo):
    # t impar y x=2^A t-7 positivo, de resto 11 módulo 15.
    modulo = 2**h
    assert 0 <= residuo < modulo and residuo%2 == 1
    t = residuo+modulo*((18*pow(2, -A, 15)-residuo)*pow(modulo, -1, 15) % 15)
    if 2**A*t <= 7:
        t += 15*modulo
    x = 2**A*t-7
    assert x > 0 and x%15 == 11 and t%modulo == residuo
    return t, x


def dirigir(a, b, c, e):
    # Los estados representan a+c*v y b+e*v. Ambos coeficientes son impares.
    assert c%2 == e%2 == 1
    if c > e:
        a, b, c, e = b, a, e, c
    p, resto = divmod(e, c)
    assert resto == 0
    g, valor = 0, p
    while valor > 1:
        valor, resto = divmod(valor, 3)
        assert resto == 0
        g += 1
    error = abs(b-p*a)+p
    r = (error-1).bit_length()
    bits = 0
    w = 0

    def tomar(cantidad, objetivo, lado):
        nonlocal a, b, c, e, w, bits
        semilla, pendiente = (a, c) if lado == 0 else (b, e)
        modulo = 2**cantidad
        digito = ((objetivo-semilla)*pow(pendiente, -1, modulo)) % modulo
        w += digito << bits
        bits += cantidad
        a += c*digito
        b += e*digito
        for _ in range(cantidad):
            c *= 3 if a%2 else 1
            e *= 3 if b%2 else 1
            a = atajo(a)
            b = atajo(b)

    for i in range(g, 0, -1):
        previo = bits
        d = b-p*a
        # Si el aditivo comparte todos los factores dos de p-1 y uno más,
        # se elige una salida impar común para quitar esa divisibilidad.
        techo = 1+2*((i & -i).bit_length()-1)
        assert (p-1)%2**(techo+1)
        if d%2**(techo+1) == 0:
            tomar(1, 1, 0)
        while (b-p*a)%2 == 0:
            assert bits-previo < techo
            tomar(1, 0, 0)
        tomar(1, 1, 0)
        p //= 3
        assert bits-previo <= techo+1 and p*c == e
        assert abs(b-p*a)+p <= error
    assert bits <= 4*g and c == e
    preparacion = bits
    while a != b:
        lado = int(a > b)
        d = abs(b-a)
        if d == 1:
            tomar(3, 4, lado)
        elif d%2 == 0:
            tomar(1, 0, lado)
        else:
            tomar(2, 1 if d%4 == 1 else 2, lado)
        assert abs(a-b) < d and c == e and bits-preparacion <= 6*r+4
    assert 0 <= w < 2**bits
    return w, bits, g, r, preparacion


def comprobar(A, h, residuo, copias):
    t, x = inicio(A, h, residuo)
    a, u = iterar(x, A+h)
    b, v = iterar(9*x+2, A+h)
    w, l, g, r, primeros = dirigir(a, b, 15*3**u, 15*3**(v+2))
    margen = max(A//33, 3-A//33)
    assert g == abs(u-v-2) <= margen+h
    assert r <= 2*g+h+8 and l <= 16*margen+22*h+52
    H = A+h+l
    if A >= 132 and h == 1:
        assert 2*H <= 3*A+150
    for z in copias:
        y = x+(15*(w+(z << l)) << (A+h))
        assert y%15 == 11 and ((y+7) >> A) % 2**h == residuo
        # Cálculo directo sin usar estados ni pesos del constructor.
        n, m = y, 9*y+2
        diferencia = -2
        for _ in range(H):
            diferencia += (n & 1)-(m & 1)
            n = (n+((n << 1)+1)*(n & 1)) >> 1
            m = (m+((m << 1)+1)*(m & 1)) >> 1
        assert n == m and diferencia == 0
    return H, g, primeros, l-primeros, t+15*(w << h)


def todos(x, h, cantidad, copias):
    # Se unen vecinos consecutivos de la columna, preservando el prefijo.
    y = x
    L = h
    w = 0
    relojes = []
    for j in range(cantidad):
        origen = (9**j*(4*y+1)-1)//4
        a, u = iterar(origen, L)
        b, v = iterar(9*origen+2, L)
        c = 15*9**j
        digito, l, _, _, _ = dirigir(a, b, c*3**u, c*3**(v+2))
        assert l <= 22*L+100
        y += 15*(digito << L)
        w += digito << (L-h)
        L += l
        relojes.append(L)
        assert y == x+15*(w << h) and 0 <= w < 2**(L-h)
    for copia in copias:
        n = y+15*(copia << L)
        final, peso = iterar(n, L)
        for j in range(1, cantidad+1):
            n = 9*n+2
            v, p = iterar(n, L)
            assert v == final and p+2*j == peso
    return w, relojes


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--hasta", type=int, required=True)
    opciones.add_argument("--bits", type=int, required=True)
    opciones.add_argument("--alturas", type=int, nargs="+", required=True)
    opciones.add_argument("--copias", type=int, nargs="+", required=True)
    opciones.add_argument("--candidatos", type=int, required=True)
    args = opciones.parse_args()
    if not __debug__ or min(args.alturas+args.copias+[args.hasta, args.bits-1, args.candidatos-1]) < 0:
        opciones.error("Activar aserciones y usar alturas y copias no negativas y bits≥1")
    total = 0
    for A in range(args.hasta+1):
        for h in range(1, args.bits+1):
            for residuo in range(1, 2**h, 2):
                comprobar(A, h, residuo, args.copias)
                total += 1
    print("Prefijos impares completos", total, "representantes por prefijo", len(args.copias))
    print("A, H, diferencia, pasos hasta igualdad de pesos, pasos de cierre, t")
    for A in args.alturas:
        H, g, preparacion, fin, t = comprobar(A, 1, 1, args.copias)
        print(A, H, g, preparacion, fin, t if t.bit_length() < 200 else f"({t.bit_length()} bits)")

    print("A, relojes sucesivos de la columna, índice w")
    for A in args.alturas:
        _, x = inicio(A, 1, 1)
        w, relojes = todos(x, A+1, args.candidatos, args.copias)
        print(A, *relojes, w if w.bit_length() < 250 else f"({w.bit_length()} bits)")
