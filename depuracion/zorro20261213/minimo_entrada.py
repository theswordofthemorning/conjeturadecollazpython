"""Mínimos de pasos hasta 2 con peso dado y entradas directas correspondientes."""
from argparse import ArgumentParser
from array import array
from pathlib import Path


def tabla(maximo, cota):
    """Primer arribo a 2. Sólo se guardan los impares y se agrupan divisiones."""
    filas = [(0, 2)]+[(2*s-1, 1) for s in range(1, maximo+1)]
    duracion = array('I', [1])
    pesos = array('I', [1])
    for n in range(3, cota+1, 2):
        x, d, w = n, 0, 0
        while x >= n and d < 2*maximo:
            x = 3*x+1
            c = (x & -x).bit_length()-1
            x >>= c
            d += c
            w += 1
        if x == 1:
            d -= 1
        elif x < n:
            d += duracion[x//2]
            w += pesos[x//2]
        # Si se agotó el reloj se conserva una duración que ya excede el máximo útil.
        duracion.append(min(d, 2*maximo))
        pesos.append(min(w, maximo+1))
        if w <= maximo and d < filas[w][0]:
            filas[w] = (d, n)
    for s in range(1, maximo+1):
        d, b = filas[s-1]
        filas[s] = min((d+2, b), filas[s])
    return filas


def plazo(r, d):
    if r <= 7:
        return 2*r
    j = d
    while 2**j >= 3**(j-d+r+4):
        j += 1
    return j


def levantar(r, j, d, b, umbral=0):
    """Construye una entrada concreta desde la derecha. No presupone el descenso."""
    if r <= 7 and j == 2*r:
        t = 2*7**r
        return 3**r*t, (4**r*t-2)//9
    i = j-d
    assert i >= 0 and 2**j < 3**(i+r+4)
    m = 2**d
    v = (b+1)*pow(3, -i-1, m) % m
    v += m*((7*pow(2, -i, 27)-v)*pow(m, -1, 27) % 27)
    c = max(27*3**r*(b+1), umbral)
    v += 27*m*max(0, 1+(c-v)//(27*m))
    t, z = divmod(3**(i+1)*v-b-1, m)
    l, y = divmod(2**i*v-7, 27)
    assert y == z == 0 and v > c and t > 0
    return 3**r*t, l


def escribir(maximo, cota, salida):
    filas = tabla(maximo+2, cota)
    contenido = ['r s L_s B cota_para_mejorar J_r k l']
    for r in range(maximo+1):
        s = r+2
        d, b = filas[s]
        faltan = (3*2**(d-1))//3**s-1
        assert faltan <= cota, (s, faltan, cota)
        j = plazo(r, d)
        k, l = levantar(r, j, d, b)
        contenido.append(f'{r} {s} {d} {b} {faltan} {j} {k} {l}')
    salida.write_text('\n'.join(contenido)+'\n', encoding='utf-8')


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--maximo', type=int, required=True)
    p.add_argument('--cota', type=int, required=True)
    p.add_argument('--salida', type=Path, required=True)
    a = p.parse_args()
    if not __debug__ or a.maximo < 0 or a.cota < 2:
        p.error('Se requieren comprobaciones activas, máximo natural y cota de al menos 2.')
    escribir(a.maximo, a.cota, a.salida)
