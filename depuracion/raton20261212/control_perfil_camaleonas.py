"""Controles deterministas del perfil de máximos y del numerador con pesos distintos."""
from argparse import ArgumentParser
from itertools import product
from math import comb

from control_cuenta_camaleonas import realizar
from control_rangos_camaleonas import historia
from control_fracciones_camaleonas import afin
from control_tres_niveles import potencial, previos

# u, q, d, w, c, b, L/k
FILAS = [(654, 412, 85, 34, 41201, 65400, 32),
         (569, 378, 120, 48, 236, 355, 61),
         (449, 330, 200, 80, 103, 140, 112)]


def centrar(x, h):
    t = x % (1 << h)
    return t if 2*t < 1 << h else t-(1 << h)


def numerador(u, v, m):
    """Solución centrada de la ecuación afín obtenida sólo de las dos palabras."""
    assert len(u) == len(v)
    p, a = afin(u)
    q, b = afin(v)
    h = len(u)
    return centrar(m*(p*b-q*a)*pow(p*q, -1, 1 << h), h)


def recorrer(u, v, m, z):
    """Actualiza el numerador en cada bit. No se mantienen iguales los pesos."""
    p = q = 1
    for i, j in zip(u, v, strict=True):
        p *= 1+2*i
        q *= 1+2*j
        z, resto = divmod((1+2*i)*(1+2*j)*z + m*(q*i-p*j), 2)
        assert resto == 0
    return z


def cotejar_filtro(hasta):
    casos = pasan = distintos = 0
    for h in range(3, hasta+1):
        palabras = [(w, realizar(w)) for w in product((0, 1), repeat=h)]
        assert len({x for w, x in palabras}) == 1 << h
        for l in range(1, (h-1)//2+1):
            m = (1 << (h-l-1))+1
            for u, x in palabras:
                cuenta = 0
                for v, y in palabras:
                    z = numerador(u, v, m)
                    assert z == centrar(m*(x-y), h)
                    final = recorrer(u, v, m, z)
                    p, a = afin(u)
                    q, b = afin(v)
                    assert (final << h) == p*q*z+m*(q*a-p*b)
                    assert (z % m == 0) == (abs(centrar(x-y, h)) < 1 << l)
                    casos += 1
                    cuenta += z % m == 0
                    distintos += p != q
                assert cuenta == (1 << (l+1))-1
                pasan += cuenta
    print(f'Filtro h=3..{hasta} y todo L con 0<2L<h | {casos} casos | {distintos} de pesos distintos | pasan {pasan}')


def prefijos(hasta):
    bajos = fallos_fuera = 0
    for a in range(hasta+1):
        for w in product((0, 1), repeat=a):
            y = realizar(w) or 1 << a
            xs, pesos, _ = historia(y, a)
            v = pesos[-1]
            techo = (3**v*y + (1 << a)-1) >> a
            if all(2*(v-s) <= a-t for t, s in enumerate(pesos)):
                bajos += 1
                assert xs[-1] == techo
                assert (xs[-1] << a) + (3**v << (a-2*v)) <= 3**v*y + (1 << a)
            else:
                fallos_fuera += xs[-1] != techo
    assert bajos == sum(comb(a, a//2) for a in range(hasta+1))
    print(f'Redondeo a=0..{hasta} | {bajos} con sufijos bajos | {fallos_fuera} fallos fuera del dominio')


def invertir(x, a, v, tabla):
    assert x % 3 and 0 <= v and 5*v+17 <= 2*a
    y = x
    faltan = v
    for t in range(a, 0, -1):
        if not faltan or 5*faltan+15 <= 2*t:
            y *= 2
        else:
            y = next(z for z in previos(y) if 2+tabla[z % 243] <= 5*(z % 2)+tabla[y % 243])
        faltan -= y & 1
    xs, pesos, _ = historia(y, a)
    assert y % 3 and xs[-1] == x and pesos[-1] == v
    assert all(0 <= 2*t-5*s <= 2*a-5*v for t, s in enumerate(pesos))
    assert (x-1) << a < 3**v*y <= x << a
    return y


def cotejar_inversas(tabla, hasta):
    casos = 0
    for x in range(1, 730):
        if x % 3:
            for a in range(9, hasta+1):
                for v in range((2*a-17)//5+1):
                    invertir(x, a, v, tabla)
                    casos += 1
    print(f'Inversas | 486 unidades hasta 729, a≤{hasta} y todo v con 5v+17≤2a | {casos} casos')


def ajustar_escalas():
    """Extremos aritméticos permitidos. No se supone que se realicen en una órbita."""
    total = 0
    for i, (u, q, d, w, c, b, _) in enumerate(FILAS):
        e, f = FILAS[i+1][4:6] if i < 2 else (1, 1)
        residuos = set()
        for n in range(10**8, 10**8+5*752):
            for s in (c*n//b+1, e*n//f):
                assert c*n < b*s and f*s <= e*n and s <= n
                k, r = divmod(5*s-2*n-17, 752)
                a, v = u*k-n, q*k-s
                assert k >= 32768 and k <= 50*a and a <= (d+1)*k
                assert v >= 0 and 2*a-5*v == r+17
                assert a+2*max(0, w*k-v) <= d*k+4*k//5 + max(0, v-w*k)
                residuos.add(r)
                total += 1
        assert len(residuos) == 752
    print(f'Ajuste de escala | {total} extremos aritméticos | 752 restos en cada fila')


def comprobar_perfil(w, a, fila, k):
    u, q, d, _, c, b, limite = fila
    j, h, l = u*k, u*k//2, limite*k
    assert k >= 2 and len(w) == j and k <= 50*a and a <= (d+2)*k
    y = realizar(w)
    if y % 3 == 0:
        y += 1 << j
    xs, pesos, _ = historia(y, j)
    assert tuple(z % 2 for z in xs[:-1]) == w and pesos[-1] == q*k
    r = 2*a-5*pesos[a]
    assert 17 <= r <= 768
    assert all(0 <= 2*t-5*pesos[t] <= r for t in range(a+1))
    assert all(b*(q*k-pesos[t]) > c*(j-t) for t in range(a, j))
    assert all(u*pesos[t] < q*t for t in range(1, j))
    assert 100*(q*k-2*pesos[h]) > k and w[-2:] == (1, 1)
    assert (xs[a]-1) << a < 3**pesos[a]*y <= xs[a] << a
    assert 2*l < h
    m = (1 << (h-l-1))+1
    z = numerador(w[:h], w[h:2*h], m)
    assert z == centrar(m*(y-xs[h]), h)
    assert (z % m == 0) == (abs(centrar(y-xs[h], h)) < 1 << l)
    return y, z % m == 0


def ejemplos(tabla, escalas):
    for fila in FILAS:
        u, q, d, w, c, b, limite = fila
        assert 5*q-2*u == 752 and 5*w == 2*d
        n = u-5
        assert n**(100*n) > (1 << (81*u))*(q**q*(n-q)**(n-q))**100
        assert u >= 4*limite
        for k in escalas:
            a, v = 5*k, 2*k-4
            largo, peso = (u-5)*k, q*k-v
            assert b*peso > c*largo
            prefijo = (0, 0, 1, 0, 1)*(k-2) + (0,)*10
            cola = tuple(((i+1)*peso)//largo-(i*peso)//largo for i in range(largo))
            y, pasa = comprobar_perfil(prefijo+cola, a, fila, k)
            print(f'Perfil u={u} k={k} | a={a} v={v} | bits origen {y.bit_length()} | pasa {int(pasa)}')
    for m in escalas:
        k, a, v = 4*m, 270*m-40, 108*m-20
        h = 898*m
        y0 = invertir(1, a, v, tabla)
        xs, pesos, _ = historia(y0, h)
        assert xs[-1] == 1 and pesos[-1] == 422*m
        w = tuple(z % 2 for z in xs[:-1]) + (1,)*h
        y, pasa = comprobar_perfil(w, a, FILAS[2], k)
        assert (y-y0) % (1 << h) == 0 and y >= 1 << h and pasa
        assert y*3**(80*k) > 1 << (200*k+4*k//5)
        print(f'Pasa con origen grande | u=449 k={k} | bits origen {y.bit_length()} | h={h} L={112*k}')


def main():
    parser = ArgumentParser()
    parser.add_argument('--filtro', required=True, type=int)
    parser.add_argument('--prefijos', required=True, type=int)
    parser.add_argument('--inversas', required=True, type=int)
    parser.add_argument('--escalas', nargs='+', required=True, type=int)
    args = parser.parse_args()
    if not __debug__ or args.filtro < 3 or args.prefijos < 1 or args.inversas < 9 or min(args.escalas) < 2:
        parser.error('Ejecutar sin -O con filtro ≥3, prefijos ≥1, inversas ≥9 y escalas ≥2')
    _, tabla = potencial(243, 45)
    ajustar_escalas()
    prefijos(args.prefijos)
    cotejar_inversas(tabla, args.inversas)
    cotejar_filtro(args.filtro)
    ejemplos(tabla, args.escalas)


if __name__ == '__main__':
    main()
