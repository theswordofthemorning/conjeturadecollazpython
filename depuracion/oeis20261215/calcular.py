"""Primer encuentro con cualquier origen positivo menor, con j <= i."""
from argparse import ArgumentParser
from pathlib import Path


def por_fechas(limite, plazo):
    # Al acabar cada ronda conocemos el menor origen de cada sitio visto.
    valores = list(range(limite + 1))
    menor = {n: n for n in range(1, limite + 1)}
    fechas = [None] * (limite + 1)
    entradas = []
    faltan = limite - 1
    for i in range(1, plazo + 1):
        for n in range(1, limite + 1):
            x = valores[n]
            y = (3*x+1)//2 if x % 2 else x//2
            valores[n] = y
            if menor.setdefault(y, n) > n:
                menor[y] = n
            # Los orígenes se procesan en orden creciente dentro de la ronda.
            if fechas[n] is None and menor[y] < n:
                fechas[n] = i
                faltan -= 1
                if y >= n:
                    entradas.append(n)
        if not faltan:
            return fechas, sorted(entradas)
    raise ValueError(f'Faltan {faltan} orígenes. Aumentar --plazo.')


def por_origen(limite, plazo):
    # Otro orden y otra clave. De cada sitio alcanzado por algún u < n
    # guardamos la menor profundidad de llegada, aun después de descender.
    reloj = {}
    fechas = [None] * (limite + 1)
    entradas = []
    for n in range(1, limite + 1):
        orbita = [n]
        for i in range(1, plazo + 1):
            x = orbita[-1]
            y = x >> 1
            if x & 1:
                y += x + 1
            orbita.append(y)
            if fechas[n] is None and reloj.get(y, plazo+1) <= i:
                fechas[n] = i
                if min(orbita) >= n:
                    entradas.append(n)
        for j, y in enumerate(orbita):
            if reloj.setdefault(y, j) > j:
                reloj[y] = j
    return fechas, entradas


def tabla(valores, inicio):
    return ''.join(f'{i} {v}\n' for i, v in enumerate(valores, inicio))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--limite', type=int, required=True)
    p.add_argument('--plazo', type=int, required=True)
    p.add_argument('--salida', type=Path)
    args = p.parse_args()
    if args.limite < 2 or args.plazo < 1:
        p.error('Se necesita limite >= 2 y plazo >= 1.')
    fechas, entradas = por_fechas(args.limite, args.plazo)
    maximo = max(fechas[2:])
    if (fechas, entradas) != por_origen(args.limite, maximo):
        raise ValueError('Diferencia entre los dos recorridos.')
    print('Máximo', maximo, 'en', fechas.index(maximo))
    print('Encuentros anteriores al descenso', len(entradas))
    for nombre, lista, inicio in [('primer_encuentro', fechas[2:], 2),
                                  ('antes_del_descenso', entradas, 1)]:
        print(nombre, ','.join(map(str, lista[:40])))
        if args.salida:
            args.salida.mkdir(exist_ok=True, parents=True)
            (args.salida/f'b_{nombre}.txt').write_text(tabla(lista, inicio), encoding='ascii')


if __name__ == '__main__':
    main()
