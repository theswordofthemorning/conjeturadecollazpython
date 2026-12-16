"""Reconstruir las dos clases y comprobar cada fecha por iteración de T."""
from argparse import ArgumentParser

from control_coste_acceso import avance, cuadrado


def iterar(z, i):
    for _ in range(i):
        z = avance(z)
    return z


def primera_cifra(modulo, ternario, binario, valor):
    return binario+modulo*((valor-binario)*pow(modulo, -1, ternario) % ternario)


def ochenta(b, indice):
    modulo = 2**(7+2*b)
    v = primera_cifra(modulo, 243, pow(3, 1-2*b, modulo), 65*pow(2, -2*b-5, 243))
    v += indice*243*modulo
    l, s = divmod(2**(2*b+5)*v-65, 243)
    t, u = divmod(3**(2*b-1)*v-1, modulo)
    k = 3**(b+3)*t
    x, p = 9*k+2, 9*l+2
    assert s == u == 0 and t % 3 and 0 <= l < k
    assert iterar(p, 2*b+5) == 1+3**(b+1)*v
    assert iterar(9*p+2, 2*b+5) == 80+modulo*81*t
    assert iterar(9*p+2, 4*b+12) == x
    if b == 2:
        assert iterar(p, 20) == k+1
        if k % 2:
            bajo = iterar(p, 21)
        else:
            menor = 16*(k//81)
            assert menor < k and iterar(81*menor+20, 5) == avance(k+1)
            bajo = iterar(9*menor+2, 3)
    elif b == 3:
        bajo = iterar(p, 20)
        assert bajo == 1+432*t
    elif b == 4:
        bajo = iterar(p, 16)
        assert 3*bajo == 2+4096*t
    else:
        bajo = iterar(p, 2*b+5)
    assert 12*(bajo+1) <= x
    if b == 2 and not indice:
        assert (k, l) == (1156437, 760581)
        y = 9*x+2
        i, z = next((i, iterar(y, i)) for i in range(121) if 12*(iterar(y, i)+1) <= x)
        print('b k l v t p A x y bajo_p i_y bajo_y')
        print(b, k, l, v, t, p, 9*p+2, x, y, bajo, i, z)
    return k


def ocho(m, indice):
    r, n = 1, (171*m+99)//100
    while 3**(r-1) < 2**m:
        r += 1
    a = n+6-2*r
    assert a >= 0 and 2**(a+2*r) <= 3**(a+r)
    modulo = 2**(2+2*r)
    v = primera_cifra(modulo, 27, pow(3, -a-3, modulo), 7*pow(2, -a-4, 27))
    k = 3**r*((3**(a+3)*v-1)//modulo)
    q = 3**(r+a+6)
    assert q**100 < 2**(172*m+2000)
    w = (m+5)//3
    g = (w+4)//5+8
    total = 2**(3*w+g)
    objetivo = 2**(3*w)*7*pow(9, -w-1, 2**g)
    u = (objetivo-9*k-3)*pow(9*q, -1, total) % total
    u += indice*total
    v += u*27*modulo
    k += q*u
    l, s = divmod(2**(a+4)*v-7, 27)
    t, resto = divmod(3**(a+3)*v-1, modulo)
    assert s == resto == 0 and k == 3**r*t and t % 3 and 0 <= l < k
    x, y = 9*k+2, 81*k+20
    assert (x+1) % 2**(m+3) == 0 and 12*(v+1) <= x
    assert iterar(9*l+2, a+4) == v
    assert iterar(81*l+20, n+12) == x
    z = iterar(y, 3*w+g)
    assert 0 < z and 12*(z+1) <= x and 3*w+g <= (16*m+14)//15+14
    return k, r, a, n+12, 3*w+g


def verificar(maximo, tope, extras):
    assert maximo >= 2 and tope >= 0
    for b in range(2, maximo+1):
        serie = [ochenta(b, u) for u in range(4)]
        assert all(j-i == 3**(3*b+7) for i, j in zip(serie, serie[1:]))
    print('Valores de b desde 2 hasta', maximo, 'con cuatro términos de cada clase')
    print('m r a j_A i_y bits_k visitas_con_multiplicidad')
    for m in [*range(tope+1), *extras]:
        k, r, a, j, i = ocho(m, 0)
        assert ocho(m, 1)[0] > k
        visitas = cuadrado(k, m) if m <= tope else '-'
        print(m, r, a, j, i, k.bit_length(), visitas)


if __name__ == '__main__':
    opciones = ArgumentParser()
    opciones.add_argument('--maximo', type=int, required=True)
    opciones.add_argument('--tope', type=int, required=True)
    opciones.add_argument('--extras', nargs='*', type=int, default=[])
    verificar(**vars(opciones.parse_args()))
