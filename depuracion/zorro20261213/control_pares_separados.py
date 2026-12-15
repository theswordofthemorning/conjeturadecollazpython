"""Control por inversas enteras, sin lectura de las pruebas de anclas."""
from argparse import ArgumentParser
from itertools import product

from control_cortes import abiertas, corte
from control_rama_impar import EXCLUIDAS, inversas
from generar_estados_dos import regiones


def padres():
    return [(r, *corte(r, 16)) for r in abiertas()[0] if r%65536 not in EXCLUIDAS]


def admisible(palabra):
    return not palabra.startswith('P') and 'PP' not in palabra and 'PIP' not in palabra


def alzar(r, x, p, palabra):
    for i, letra in enumerate(palabra):
        if x%2 != int(letra == 'I'):
            r += 9 << (16+i)
            x += 3**(p+2)
        p += x%2
        x = (3*x+1)//2 if x%2 else x//2
    return r, x, p


def palabra_de(n, largo):
    x, _ = corte(n, 16)
    letras = ''
    for _ in range(largo):
        letras += 'PI'[x%2]
        x = (3*x+1)//2 if x%2 else x//2
    return letras


def comprobar(largo):
    datos = padres()
    assert len(datos) == 6800
    pares = sorted({(k, c) for k, c, _ in regiones() if k <= 6 and 4*c < 13*2**k})
    assert len(pares) == 81
    for k, c in pares:
        for r, x, p in datos:
            y = ((x+7) << k)-2*c-1
            assert next(inversas(y, p+2, 16-k), None) is None, (r,k,c,y)
    print('Padres, estados terminales, cruces sin visitante', len(datos), len(pares), len(datos)*len(pares))
    cuenta = [1, 1, 2]
    for i in range(3, largo+1):
        cuenta.append(cuenta[i-1]+cuenta[i-3])
    for i in range(largo+1):
        assert cuenta[i] == sum(admisible(''.join(p)) for p in product('PI', repeat=i))
    print('Palabras admisibles desde longitud cero', cuenta)
    for r, x, p in datos[::137]:
        for t in range(2**largo):
            n = r+589824*t
            w = palabra_de(n, largo)
            assert alzar(r,x,p,w) == (n,*corte(n,16+largo))
    print('Levantamientos contrastados', len(datos[::137])*2**largo)
    n = 55043931
    assert any(n%589824 == r for r,_,_ in datos)
    assert palabra_de(n, 8) == 'IPIPIPIP'
    assert corte(n,24) == (47076958,15)
    assert 3**17 < 9 << 24
    print('Borde del umbral', n, n%589824, palabra_de(n, 8), *corte(n,24), 3**17, 9 << 24)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--largo', type=int, required=True)
    comprobar(parser.parse_args().largo)
