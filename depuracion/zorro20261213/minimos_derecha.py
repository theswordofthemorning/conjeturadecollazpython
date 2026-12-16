"""Plazos candidatos para y con i=0 y con i≥1 por entradas a 20 y 61."""
from argparse import ArgumentParser
from pathlib import Path


def candidatos(maximo, cota, reloj):
    tabla = {}
    for b in range(1, cota+1, 2):
        z, peso = b, 0
        for d in range(reloj+1):
            if z <= 2:
                break
            if z in (20, 61):
                r = peso-4-(z == 61)
                if 2 <= r <= maximo:
                    tabla[r, z] = min((d, b, z), tabla.get((r, z), (reloj+1,)))
                if z == 20:
                    break
            impar = z % 2
            z = (3*z+1)//2 if impar else z//2
            peso += impar
    return tabla


def exceso(r, d):
    n = 0
    while 2**(n+d) >= 3**(n+r+4):
        n += 1
    return d+n


def construir(r, i, j, d, b):
    n = j-i-d
    a = -21*pow(3, -r-4, 2**i) % 2**i
    modulo = 2**(i+d)
    u = (b+1+2**d*a)*pow(3, -n-1, modulo) % modulo
    u += modulo*((7*pow(2, -n, 27)-u)*pow(modulo, -1, 27) % 27)
    pendiente = 3**(n+r+4)-2**(n+d)
    assert pendiente > 0
    inferior = max(7//2**n, (b+1)//3**(n+1),
                   (27*3**r*(b+1)-7*2**d)//pendiente)
    u += 27*modulo*max(0, (inferior-u)//(27*modulo)+1)
    l, e = divmod(2**n*u-7, 27)
    t, f = divmod(3**(n+1)*u-b-1, 2**d)
    k = 3**r*t
    assert e == f == 0 and 0 <= l < k and (81*k+21) % 2**i == 0
    return k, l


def generar(maximo, cota, reloj, salida):
    tabla = candidatos(maximo, cota, reloj)
    lineas = ['r i D b C j k l']
    for r in range(2, maximo+1):
        directo = tabla[r, 20]
        libre = min(directo, tabla.get((r, 61), directo))
        for i, (d, b, c) in enumerate((directo, libre)):
            assert 21*2**(d-1)//3**(r+4)-1 <= cota
            j = i+exceso(r, d)
            k, l = construir(r, i, j, d, b)
            lineas.append(f'{r} {i} {d} {b} {c} {j} {k} {l}')
    salida.write_text('\n'.join(lineas)+'\n', encoding='utf-8')


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--maximo', type=int, required=True)
    p.add_argument('--cota', type=int, required=True)
    p.add_argument('--reloj', type=int, required=True)
    p.add_argument('--salida', type=Path, required=True)
    a = p.parse_args()
    if not __debug__ or a.maximo < 2 or a.cota < 1 or a.reloj < 1:
        p.error('Usar comprobaciones activas, máximo ≥2 y cotas positivas.')
    generar(**vars(a))
