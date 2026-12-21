"""Codex B. Segunda cuenta por palabras de paridad y longitud del sufijo."""
import argparse
from pathlib import Path
from collections import Counter, defaultdict

M = 589824


def admite(x, z, j, w, u, anterior):
    # El antecesor coincidente reproduce una fecha ya excluida.
    # Se recorre por anchura, agrupando por peso de la parte invertida.
    if 3**w < 2**j:
        return True
    partes = [(z, 0)]
    for d in range(1, j+4):
        proximos = []
        for y, p in partes:
            if (d != 1 or anterior == 1) and d-p <= j-w+1:
                proximos.append((2*y, p))
            if (d != 1 or anterior == 0) and y % 3 == 2 and p < w+u:
                proximos.append((2*y//3, p+1))
        partes = []
        for y, p in proximos:
            a, b = 3**w << d, 3**p << j
            if a < b or (a == b and y < x):
                return True
            if d-p <= j-w+(u == 2):
                partes.append((y, p))
        if not partes:
            break
    return False


def padres(fichero):
    cabeceras = defaultdict(list)
    for linea in fichero.read_text().splitlines():
        x = int(linea.split()[0])
        cabeceras[x % 65536].append(x)
    assert len(cabeceras) == 1360
    for h, v in cabeceras.items():
        assert len(v) == 5
        z, w = h, 0
        for _ in range(16):
            w += z % 2
            z = z//2 if z % 2 == 0 else (3*z+1)//2
        yield h, z, w, v


def cuenta(fichero):
    # Se parte de la exclusión a fecha 16 de CodexBOcho.py.
    # Mientras no haya pase para ninguna de las cinco, se ramifica.
    # Una reunión con u=0 evita repetir la visita en sus homólogos.
    actual = list(padres(fichero))
    print('g grupos todos ninguno separados')
    print(0, 1360, 0, 1360, 0)
    for j in range(17, 24):
        g = j-16
        modulo = 2**g
        unidad = pow(9, -1, modulo)
        proxima = []
        casos = []
        for origen, z, w, lista in actual:
            for bit in range(2):
                alto = (bit-z) % 2
                x = origen+2**(j-1)*alto
                fin = ((1+2*bit)*(z+3**w*alto)+bit)//2
                v = w+bit
                if admite(x, fin, j, v, 0, bit):
                    continue
                estados = []
                for r in lista:
                    t = (x-r)//65536*unidad % modulo
                    a = r+M*t
                    assert a % 2**j == x
                    b = fin+3**v*(a//2**j)
                    estados.append((r, t, a, int(admite(a, b, j, v, 2, bit))))
                n = sum(f[3] for f in estados)
                if n == 0:
                    proxima.append((x, fin, v, lista))
                elif n != 5:
                    casos.append((x, estados))
        assert len(casos) == int(g == 7)
        for x, estados in casos:
            print('separacion g', g, 'cabecera', x % 65536, 'resto', x//65536)
            for f in estados:
                print(*f)
        print(g, 1360*modulo, 1360*modulo-len(proxima)-len(casos), len(proxima), len(casos))
        actual = proxima


if __name__ == '__main__':
    assert __debug__
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('padres', type=Path)
    cuenta(p.parse_args().padres)
