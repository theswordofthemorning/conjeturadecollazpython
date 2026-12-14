"""Separación racional de potencias y control por trayectorias de los dos relojes."""
import argparse
from fractions import Fraction
from math import gcd

from control_nuevas_marcas import camino, reducida
from control_extensiones import recorrido


def fallo(l):
    """Los dos vecinos de 2^q entre las potencias de 3, con divisor el mayor."""
    h = 9*3**(l//4)
    if h*2 > 1 << l:
        return 0, 1
    inferior, p = 1, 0
    for q in range(1, 15*l*l+1):
        a = 1 << q
        if 3*inferior <= a:
            inferior *= 3
            p += 1
        assert inferior <= a < 3*inferior
        if ((a-inferior) << l) < h*a:
            return q, p
        if ((3*inferior-a) << l) < h*3*inferior:
            return q, p+1
    return None


def logaritmo(entero, n):
    z = Fraction(entero-1, entero+1)
    inferior = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    superior = inferior+2*z**(2*n+1)/((2*n+1)*(1-z*z))
    return inferior, superior


def separacion(n):
    assert fallo(28) == (1054, 665)
    for l in range(29, 37):
        assert fallo(l) is None
    print('Potencias vecinas. Falla L=28 con q=1054 p=665. Pasan L=29…36.')
    a, b = logaritmo(2, n)
    c, d = logaritmo(3, n)
    assert c > 1 and a > 0
    for desde, hasta, p, q in [(37, 90, 79335, 125743), (91, 1023, 10781274, 17087915)]:
        m = 15*hasta**2
        error = max(abs(q*a/d-p), abs(q*b/c-p))
        assert gcd(p, q) == 1 and q > m and 2*m*error < 1
        for l in range(desde, hasta+1):
            assert (1 << l) >= 36*q*3**(l//4)
        print(f'L={desde}…{hasta}, p={p} q={q} H={m}, 2H|qα−p|<1 con {n} términos.')
    for l in (1024, 1025):
        assert 1 << (l//2) >= 21600*(15*l*l)**14
    assert 513**28 < 2*512**28
    print('L≥1024. Bases e inducción de la desigualdad de enteros correctas.')


def bloques(maximo):
    minimo = None
    for l in range(1, maximo+1):
        n = 6*l*l
        for i in (1, n):
            x, y = (9**i-1)//8, (9**(i+l)-1)//8
            sx, sy = recorrido(x, 2*n)[1], recorrido(y, 2*n)[1]
            assert max(sx, sy) >= l
            minimo = min(minimo or max(sx, sy), max(sx, sy))
    print(f'Impares hasta 12L² desde pares en 1 y 6L² para L=1…{maximo}. Mínimo máximo={minimo}.')


def relojes(l, tope):
    assert l == 29 and 2*tope+l//4 <= 15*l*l
    anteriores = []
    nuevos = []
    casos = 0
    limite = 2*tope+l//4
    for b in range(1, tope+1):
        m = 2*b+l//4
        x = (9**b-1)//8
        sitios = camino(x, limite)
        cimas = [camino(3**e-1, limite+3) for e in (2*b-1, 2*b)]
        assert all(fila[3:] == sitios for fila in cimas)
        if recorrido(x, m)[1] >= l:
            casos += 1
            clave = reducida(b, m)
            tiempos = {u: j for j, u in enumerate(sitios[:m+1])}
            assert len(tiempos) == m+1
            ambas = set(cimas[0][:m+1]+cimas[1][:m+1])
            libre = True
            for i, (v, previas) in enumerate(anteriores, 1):
                iguales = [j for j in range(m+1) if v[j] in tiempos]
                assert all(tiempos[v[j]] == j for j in iguales)
                assert bool(iguales) == (clave == reducida(i, m))
                if iguales:
                    libre = False
                else:
                    assert all(ambas.isdisjoint(z[:m+1]) for z in previas)
            if libre:
                nuevos.append(b)
        anteriores.append((sitios, cimas))
    print(f'L={l} hasta b={tope}, con al menos L impares={casos}, sin descenso={len(nuevos)}.')
    print(f'Primeros diez índices sin descenso del control: {nuevos[:10]}')


def primera(l, tope, ancho):
    """Busca la primera cuenta alta. Lee las paridades por tramos de ancho fijo."""
    paso = 1 << ancho
    tabla = [recorrido(x, ancho) for x in range(paso)]
    potencias = [3**p for p in range(ancho+1)]
    semilla = 0
    record = 0
    for b in range(1, tope+1):
        semilla = 9*semilla+1
        m = 2*b+l//4
        if m < l:
            continue
        x = semilla % (1 << m)
        s = 0
        for _ in range(m//ancho):
            y, p = tabla[x % paso]
            x = y+potencias[p]*(x >> ancho)
            s += p
        s += recorrido(x, m % ancho)[1]
        if s >= l:
            assert semilla == (9**b-1)//8
            assert recorrido(semilla, m)[1] == s
            assert b <= 6*l*l+l and record < l
            print(f'L={l}, primera cuenta alta b={b}, plazo={m}, impares={s}, '
                  f'máximo previo con m≥L={record}.')
            return b
        record = max(record, s)
    raise AssertionError((l, tope))


def completos(tope):
    """Desde cada Mersenne, con los dos prefijos de subida incluidos."""
    m = 2*tope+7
    anteriores = [camino((1 << e)-1, e+m) for e in range(1, 2*tope+1)]
    libres = []
    for b in range(2, tope+1):
        plazo = 2*b+7
        sitios = set()
        for f in (2*b-1, 2*b):
            sitios.update(anteriores[f-1][:f+plazo+1])
        if all(sitios.isdisjoint(anteriores[e-1][:e+plazo+1]) for e in range(1, 2*b-1)):
            libres.append(b)
    print(f'Prefijos completos 2≤b≤{tope}, margen 2b+7, sin descenso={len(libres)}.')
    print(f'Últimos diez del control completo: {libres[-10:]}')


def verificar_prefijos(b, l, ancho):
    """Si dos recorridos se cruzan, el extremo de uno pertenece al otro."""
    m = 2*b+l//4
    sitios = set()
    finales = set()
    for f in (2*b-1, 2*b):
        fila = camino((1 << f)-1, f+m)
        sitios.update(fila)
        finales.add(fila[-1])
    assert len(finales) == 1
    meta = finales.pop()
    resto = meta+1
    for p in (2, 3):
        while resto % p == 0:
            resto //= p
    assert resto > 1   # No aparece durante ninguna subida ni justo en su cima.
    paso = 1 << ancho
    tabla = [recorrido(x, ancho) for x in range(paso)]
    potencias = [3**p for p in range(ancho+1)]
    bits = meta.bit_length()
    potencia = 1
    for e in range(1, 2*b-1):
        potencia *= 3
        x = potencia-1
        for _ in range(m//ancho):
            if abs(x.bit_length()-bits) <= ancho:
                fila = camino(x, ancho)
                assert meta not in fila
                x = fila[-1]
            else:
                y, p = tabla[x % paso]
                x = y+potencias[p]*(x >> ancho)
        fila = camino(x, m % ancho)
        assert meta not in fila and fila[-1] not in sitios
    print(f'Prefijos verificados para f={2*b-1},{2*b} contra e=1…{2*b-2} hasta f+{m} y e+{m}.')


def principal():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument('--terminos', type=int, required=True)
    lector.add_argument('--bloques', type=int, required=True)
    lector.add_argument('--relojes', type=int, required=True)
    lector.add_argument('--primera', type=int, nargs=3, required=True)
    opciones = lector.parse_args()
    separacion(opciones.terminos)
    bloques(opciones.bloques)
    relojes(29, opciones.relojes)
    completos(opciones.relojes)
    assert 2**512 >= 2400*(30*4103**2)**14
    assert 513**28 < 2*512**28
    b = primera(*opciones.primera)
    verificar_prefijos(b, opciones.primera[0], opciones.primera[2])


if __name__ == '__main__':
    principal()
