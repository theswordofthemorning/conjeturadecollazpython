"""Contar las mismas prolongaciones por el último paso del bloque."""
from argparse import ArgumentParser
from collections import Counter
from csv import writer
from pathlib import Path


def grupos(padres):
    cuenta = Counter()
    for linea in padres.read_text(encoding='utf-8').splitlines():
        r = int(linea.split()[0])
        # La variación de T^16 es múltiplo de 3^w.
        z = r % 65536
        w = 0
        for i in range(16):
            b = z & 1
            w += b
            z = (z*(2*b+1)+b) >> 1
        z += 1
        a = 0
        while a < w and z % 3 == 0 and (3**(w-a-1) >> (15-a)) > 0:
            z //= 3
            a += 1
        cuenta[w, a] += 1
    assert len(cuenta) > 1 and sum(cuenta.values()) == 6800
    return cuenta


def calcular(bits, b, w, a):
    u = b+2
    extra = 0
    while 1 << (u+extra+1) <= 3**u:
        extra += 1
    tabla = {i: 1 for i in range(bits+1)}
    total = 1
    ultimo = 0
    k = 0
    minimos = []
    while tabla or k < 2:
        # Con k ceros, hace falta que el precio gane sobre
        # la mayor cantidad entera admisible de pares.
        h = a if not k else 0
        q = 3**h
        tope = (1 << h) << (16-w+extra+k)
        i = 0
        while q <= tope:
            i += 1
            q *= 3
            tope *= 2
        minimos.append(i)
        fila = {}
        suma = 0
        if tabla:
            for l in range(min(tabla)+1+i, bits+1):
                # Acabar en uno, o en cero con i unos ya leídos.
                suma += tabla.get(l-1-i, 0)
                fila[l] = suma
        total += suma
        if suma:
            ultimo = k+1
        tabla = fila
        k += 1
    return minimos[0], minimos[1], ultimo, total


def segundo(op):
    casos = grupos(op.padres)
    with op.salida.open('w', encoding='utf-8', newline='') as f:
        out = writer(f, lineterminator='\n')
        out.writerow('nivel peso descuento padres primera segunda ceros palabras'.split())
        for b in range(op.tritos+1):
            for (w, a), n in sorted(casos.items()):
                out.writerow((b, w, a, n, *calcular(op.bits, b, w, a)))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('padres', 'salida'):
        p.add_argument('--'+campo, type=Path, required=True)
    for campo in ('bits', 'tritos'):
        p.add_argument('--'+campo, type=int, required=True)
    segundo(p.parse_args())
