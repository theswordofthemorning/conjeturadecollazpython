"""Cruce de reunión directa y descenso en la misma pareja. No se para en 1."""
from argparse import ArgumentParser
from collections import Counter

from saltos_simultaneos import leer


def negativo(d):
    z = -(3*9**d+1)//4
    assert 4*z == -(3*9**d+1) and abs(z) > 2**(3*d-1)
    objetivo = 7 if d == 1 else 3*d
    t = pares = 0
    while pares < objetivo:
        assert z < -1
        pares += z % 2 == 0
        z = (3*z+1)//2 if z % 2 else z//2
        t += 1
    assert t <= max(20, (4*d+1)*(2**(3*d)-1))
    return t


def comprobar_prefijo(tope):
    longitud = max(negativo(d) for d in range(1, tope+1))
    print('Distancias y prefijo de impares', tope, longitud)
    for r in (2, 8):
        k = 2**longitud + (-(r+1)*pow(9, -1, 2**longitud)) % 2**longitud
        x = 9*k+r
        assert leer(x, longitud)[1][-1] == longitud
        y = x
        for d in range(1, tope+1):
            y = 9*y+2
            j = longitud-leer(y, longitud)[1][-1]-2*d
            assert j >= (5 if d == 1 else d)


def cruce(h, saltos):
    plazo = h+h//20
    cuenta = Counter()
    for k in range(2**h, 2**(h+1)):
        x = 9*k+2
        origen, u = leer(x, plazo)
        y = x
        libre = True
        for d in range(1, saltos+1):
            y = 9*y+2
            sitios, v = leer(y, plazo)
            libre &= set(origen).isdisjoint(sitios)
            if d == 1:
                directo = not set(origen[:h+1]).isdisjoint(sitios[:h+1])
                bajos = 12*(max(min(origen[:h+1]), min(sitios[:h+1]))+1) <= x
                cuenta['directo'] += directo
                cuenta['bajos'] += bajos
                cuenta['ambas'] += directo and bajos
                cuenta['ninguna'] += not (directo or bajos)
                if not bajos:
                    assert 12*(19*3**max(u[h], v[h]+2)+1) > x
        duro = libre and min(origen) == x
        cuenta['duros'] += duro
        if duro:
            assert not (directo or bajos)
            if 'primero' not in cuenta:
                cuenta['primero'] = x
    assert cuenta['directo']+cuenta['bajos']-cuenta['ambas']+cuenta['ninguna'] == 2**h
    print(h, plazo, *(cuenta[c] for c in
                      ('directo', 'bajos', 'ambas', 'ninguna', 'duros', 'primero')))


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--alturas', nargs='+', required=True, type=int)
    p.add_argument('--saltos', required=True, type=int)
    p.add_argument('--prefijo', required=True, type=int)
    a = p.parse_args()
    if not __debug__ or min(*a.alturas, a.saltos, a.prefijo) < 1:
        p.error('Usar parámetros positivos y comprobaciones activas.')
    comprobar_prefijo(a.prefijo)
    print('h H reunión_h dos_bajos_h ambas_h ninguna_h sin_descenso_ni_reunión_H primer_x')
    for h in a.alturas:
        cruce(h, a.saltos)
