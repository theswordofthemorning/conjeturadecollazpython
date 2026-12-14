"""Nuevas marcas por capa, con dos representaciones independientes."""
import argparse
from math import comb

from control_extensiones import rama, recorrido


def reducida(i, m):
    x = rama(i, m)
    z, s = -1, 0
    for t in range(m):
        if x & 1:
            z = 3*z+(8 << t)
            s += 1
            x = (3*x+1)//2
        else:
            x //= 2
    return 2*i+s, z


def directa(i, m):
    x, s = recorrido((9**i-1)//8, m)
    return 2*i+s, (x << (m+3))-3**(2*i+s)


def periodo(m, tope):
    p = 1 << m
    vistas = {}
    nuevas = []
    capas = [set() for _ in range(m+1)]
    ultimo = None
    serie = maximo = 0
    for i in range(p-m//2, 2*p):
        marca = reducida(i, m)
        if m <= tope:
            assert directa(i, m) == marca
        j = vistas.setdefault(marca, i)
        if i >= p:
            if i == j:
                nuevas.append(i)
            s = marca[0]-2*i
            assert j % p not in capas[s]
            capas[s].add(j % p)
            serie = serie+1 if ultimo == marca else 1
            maximo = max(serie, maximo)
            ultimo = marca
    assert [len(grupo) for grupo in capas] == [comb(m, s) for s in range(m+1)]
    restos = {i % p for i in nuevas}
    assert all(grupo <= restos for grupo in capas)
    assert len(nuevas) >= comb(m, m//2)
    hueco = max(j-i-1 for i, j in zip(nuevas, nuevas[1:]+[p+nuevas[0]]))
    assert hueco <= m//2
    if m <= tope:
        anteriores = set()
        for i in range(1, 3*p):
            par = directa(i, m)
            if i > m//2:
                assert (par not in anteriores) == (i % p in restos)
            anteriores.add(par)
    print(f'm={m} periodo={p} central={comb(m,m//2)} nuevas={len(nuevas)} '
          f'hueco={hueco} serie_interna={maximo}')


def camino(x, m):
    sitios = []
    for _ in range(m+1):
        sitios.append(x)
        x = (3*x+1)//2 if x % 2 else x//2
    return sitios


def comparar(tope):
    """Todas las parejas de índices y todos los tiempos, incluidas las dos cimas."""
    limite = 6*tope//5
    anteriores = []
    libres = []
    cotejos = 0
    for b in range(1, tope+1):
        u = camino((9**b-1)//8, limite)
        cimas = [camino(3**e-1, limite+3) for e in (2*b-1, 2*b)]
        assert all(z[3:] == u for z in cimas)
        m = 6*b//5
        if b >= 55:
            assert 12*6**m <= 9**b
            marca = reducida(b, m)
            tiempos = {x: t for t, x in enumerate(u[:m+1])}
            assert len(tiempos) == m+1
            ambas = set(cimas[0][:m+1]+cimas[1][:m+1])
            libre = True
            for i, (v, previas) in enumerate(anteriores, 1):
                primer = None
                for j in range(m+1):
                    t = tiempos.get(v[j])
                    if t is not None:
                        assert j == t
                        if primer is None:
                            primer = t
                assert (primer is not None) == (marca == reducida(i, m))
                if primer is not None:
                    assert reducida(i, primer) == reducida(b, primer)
                    libre = False
                else:
                    assert all(ambas.isdisjoint(z[:m+1]) for z in previas)
                cotejos += 1
            if libre:
                libres.append(b)
        anteriores.append((u, cimas))
    for r in range(28, tope//5+1):
        assert any(2*r <= b <= 5*r for b in libres)
    print(f'Relojes libres b=55…{tope}, pares={cotejos}, sin descenso={len(libres)}')
    print(f'Primeros diez índices sin descenso a fecha 6b//5: {libres[:10]}')


def principal():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument('--maximo', type=int, required=True)
    lector.add_argument('--directo', type=int, required=True)
    lector.add_argument('--relojes', type=int, required=True)
    opciones = lector.parse_args()
    assert 0 <= opciones.directo <= opciones.maximo
    for m in range(opciones.maximo+1):
        periodo(m, opciones.directo)
    assert opciones.relojes >= 140
    comparar(opciones.relojes)


if __name__ == '__main__':
    principal()
