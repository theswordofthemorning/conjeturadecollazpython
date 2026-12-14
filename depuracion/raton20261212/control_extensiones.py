"""Contrastar las cuentas de extensiones por residuos, trayectorias y paridades."""
import argparse


def recorrido(x, pasos):
    peso = 0
    for _ in range(pasos):
        if x % 2:
            peso += 1
            x = (3*x+1)//2
        else:
            x //= 2
    return x, peso


def coincide(x, y, g, pasos):
    a, p = recorrido(x, pasos)
    b, q = recorrido(y, pasos)
    return (a, p) == (b, q+g)


def rama(n, bits):
    """Los bits bajos de (9^n-1)/8, incluidos los tres que se dividen."""
    return (pow(9, n, 2**(bits+3))-1)//8


def acierto_m(n, pasos):
    # Truncar el primer sitio y reconstruir el segundo con la misma cola.
    a = rama(n, pasos)
    b = 9**7*a+(9**7-1)//8
    assert b % (1 << pasos) == rama(n+7, pasos)
    return coincide(a, b, 14, pasos)


def acierto_fila(p, k, pasos):
    x = (3**p*(6*k+1)+1)//2
    return coincide(x, 729*x, 6, pasos)


def arbol(a, b, p, q, k):
    """La primera bifurcación ya parte de los sitios tras el prefijo."""
    if (a, p) == (b, q):
        cantidad = 1 << k
    elif abs(p-q) > k or not k:
        cantidad = 0
    else:
        cantidad = 0
        for i in (0, 1):
            x, y = a+i*3**p, b+i*3**q
            u, v = x & 1, y & 1
            cantidad += arbol((3**u*x+u) >> 1, (3**v*y+v) >> 1, p+u, q+v, k-1)
    g = abs(p-q)
    assert cantidad * 9**g * 72**k <= 8**g * 145**k
    return cantidad


def contar(x, y, g, h):
    a, p = recorrido(x, h)
    b, q = recorrido(y, h)
    return arbol(a, b, p, q+g, h)


def bloque(h, p, n, k):
    m = 1 << h
    assert 0 <= n < m and 0 <= k < m
    inicial = rama(n, 2*h)
    a = (3**p*(6*k+1)+1)//2
    indices = set()
    filas = set()
    exitos_m = exitos_f = 0
    for j in range(m):
        i = n+m*(m+j)
        l = k+m*(m**3+j)
        paso_m = i.bit_length()-1
        paso_f = ((l+1).bit_length()-1)//2
        assert paso_m == paso_f == 2*h
        u = rama(i, 2*h)
        b = (3**p*(6*l+1)+1)//2
        assert (u-inicial) % m == (b-a) % m == 0
        indices.add((u-inicial)//m % m)
        filas.add((b-a)//m % m)
        exitos_m += acierto_m(i, paso_m)
        exitos_f += acierto_fila(p, l, paso_f)
    assert len(indices) == len(filas) == m
    assert exitos_m == contar(inicial, 4782969*inicial+597871, 14, h)
    assert exitos_f == contar(a, 729*a, 6, h)
    print(f'h={h} n={n} M={exitos_m}/{m} p={p} k={k} fila={exitos_f}/{m}')
    return exitos_m, exitos_f


def tabla(a, b, g, k):
    return [w for w in range(1, 1 << k, 2) if coincide(a+w, b+3**g*w, g, k)]


def altura(s):
    assert s >= 300
    k, objetivo = (15, 5731) if s % 2 else (10, 941)
    modulo = 1 << k
    q = (pow(9, 2**s, 2**(s+3+k))-1) >> (s+3)
    c = pow(3, 188+(s-300)//2, modulo)*q % modulo
    t = objetivo*pow(c, -1, modulo) % modulo
    assert t % 2 and t < modulo
    n = 12+(t << s)
    limite = n.bit_length()-1
    assert n % 4 == 0 and limite < s+k
    assert not acierto_m(n, limite)
    for v in (t, t+modulo, t+13*modulo, t+2, 1):
        i = 12+(v << s)
        assert not acierto_m(i, s+k-1)
        assert acierto_m(i, s+k) == (v % modulo == t)
        u = rama(i+6, 143)
        assert coincide(u, 9*u+1, 2, 143)
    print(f's={s} k={k} t={t} mod {modulo} exceso={s+k-limite}')
    return t


def controlar_cotas(hasta):
    # E_h es el término añadido al iterar la palabra, comenzando en cero.
    for h in range(hasta+1):
        for g, b in ((6, 0), (14, (9**7-1)//8)):
            total = 0
            for x in range(1 << h):
                for y in (x, 3**g*x+b):
                    a, p = recorrido(y, h)
                    total += (a << h) - 3**p*y
            assert 2*total == h*4**h
    assert 2*8**14*145**128 < 9**14*144**128
    assert recorrido(597871, 86) == (1, 42)
    assert recorrido(-7, 3) == (-7, 2)
    assert recorrido(-5103, 36) == (-1, 15)
    print(f'Momentos de ambas ramas hasta h={hasta}, constantes y sombras correctos.')


def marcas(tope):
    # En el reloj m se añaden las semillas U_m. Se guarda el primer índice por marca.
    activos = []
    nuevas = []
    copia = 0
    primera = None
    for m in range(1, tope+1):
        a, p = recorrido((9**m-1)//8, m)
        propio = (a, p+2*m)
        if propio in activos:
            i = activos.index(propio)+1
            if primera is None:
                primera = (m, i)
            assert coincide((9**i-1)//8, (9**m-1)//8, 2*(m-i), m)
        else:
            nuevas.append(m)
        if m > 7 and activos[m-8] == propio:
            copia += 1
        activos.append(propio)
        activos = [((3*v+1)//2, q+1) if v%2 else (v//2, q) for v, q in activos]
        if m & (m-1) == 0 or m == tope:
            print(f'hasta {m} primeras={len(nuevas)} repetidas={m-len(nuevas)} salto7={copia}')
    print(f'Primer par con marca repetida {primera}. Últimas nuevas {nuevas[-10:]}')


def principal():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument('--bits', nargs='+', type=int, required=True)
    lector.add_argument('--alturas', nargs='+', type=int, required=True)
    lector.add_argument('--marcas', type=int, required=True)
    lector.add_argument('--momento', type=int, required=True)
    lector.add_argument('--copias', nargs='+', type=int, required=True)
    opciones = lector.parse_args()
    controlar_cotas(opciones.momento)
    marcas(opciones.marcas)
    for h in opciones.bits:
        m = 1 << h
        bloque(h, 2, m-1, m-1)
        if h:
            # Una clase de debut al paso 33 y una reunión al paso 17.
            n = (684105279-13)//2 % m
            k = (93211-2)*pow(9, -1, m) % m
            a, b = bloque(h, 1, n, k)
            if h == 16:
                assert a and b
    assert tabla(2, 1, 3, 9) == []
    assert tabla(2, 1, 3, 10) == [941]
    assert tabla(1, 2, 4, 14) == []
    assert tabla(1, 2, 4, 15) == [5731]
    print('Hojas impares al primer coste par [941], impar [5731].')
    for s in opciones.alturas:
        t = altura(s)
        if s % 512 == 364:
            assert t == 1
    for v in opciones.copias:
        n = 12+(v << 143)
        a = rama(n+6, 143)
        b = 9*a+1
        assert b % (1 << 143) == rama(n+7, 143)
        assert coincide(a, b, 2, 143)
        assert not coincide(a, b, 2, 142)
    assert coincide((9**18-1)//8, (9**19-1)//8, 2, 143)
    print(f'Descenso de dos, comprobados {len(opciones.copias)} parámetros.')


if __name__ == '__main__':
    principal()
