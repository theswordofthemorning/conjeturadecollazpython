"""Comprobar mínimos por pasos individuales, árbol inverso y testigos."""
from argparse import ArgumentParser
from array import array
from hashlib import sha256
from pathlib import Path


def paso(x):
    return (x//2 if x % 2 == 0 else (3*x+1)//2)


def leer(x, j):
    w = 0
    for _ in range(j):
        w += x % 2
        x = paso(x)
    return x, w


def duraciones(s, tope):
    # Conservar pares e impares. Llevar la suma de pasos y de pesos a la
    # primera visita, sin seguir el ciclo en el cálculo de cada duración.
    exceso = 2*s+1
    tiempos = array('I', [exceso, 1, 0])
    pesos = array('I', [0, 1, 0])
    minimos = [0]+[exceso]*s
    for n in range(1, tope+1):
        if n >= 3:
            z, d, w = n, 0, 0
            while z >= n and d < exceso:
                w += z % 2
                z = paso(z)
                d += 1
            if z < n:
                d += tiempos[z]
                w += pesos[z]
            tiempos.append(min(d, exceso))
            pesos.append(min(w, s+1))
        d, w = tiempos[n], pesos[n]
        if w <= s and d < minimos[w]:
            minimos[w] = d
    mejores = []
    for w in range(s+1):
        mejores.append(min(minimos[u]+2*(w-u) for u in range(w+1)))
    return mejores


def inversas(nivel):
    for n in nivel:
        yield 2*n
        if n % 3 == 2:
            yield (2*n-1)//3


def primer_acceso(k, j):
    nivel = [9*k+2]
    for d in range(j+1):
        if any((a % 9 == 2 and a < 9*k+2) or
               (a % 81 == 20 and a < 81*k+20) for a in nivel):
            return d
        nivel = list(inversas(nivel))
    return None


def comprobar(archivo, maximo, cota, arbol):
    lineas = archivo.read_text(encoding='utf-8').splitlines()
    assert lineas[0] == 'r s L_s B cota_para_mejorar J_r k l'
    assert len(lineas) == maximo+2
    filas = [tuple(map(int, l.split())) for l in lineas[1:]]
    tope = max(f[4] for f in filas)
    assert 0 <= tope <= cota
    minimos = duraciones(maximo+2, max(2, tope))
    print('sha256', sha256(archivo.read_bytes()).hexdigest())
    print('r s L_s B cota_para_mejorar J_r')
    for n, (r, s, d, b, u, j, k, l) in enumerate(filas):
        assert r == n and s == r+2 and 0 < b and d == minimos[s]
        assert leer(b, d) == (2, s)
        assert (u+1)*3**s <= 3*2**(d-1) < (u+2)*3**s
        if r >= 8:
            assert j >= d and 2**j < 3**(j-d+r+4)
            assert j == d or 2**(j-1) >= 3**(j-d+r+3)
        else:
            assert j == 2*r
        assert 0 <= l < k and k % 3**r == 0
        assert leer(81*l+20, j)[0] == 9*k+2
        if r <= arbol:
            assert primer_acceso(k, j) == j
        if r in (0, 1, 5, 7, 8, 9, 17, 20, 28, 41, 61, 80, 100, 150, 193, 199, maximo):
            print(r, s, d, b, u, j)
    print('Filas', len(filas), 'cota máxima', tope, 'árbol inverso hasta r', arbol)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--archivo', type=Path, required=True)
    p.add_argument('--maximo', type=int, required=True)
    p.add_argument('--cota', type=int, required=True)
    p.add_argument('--arbol', type=int, required=True)
    a = p.parse_args()
    if not __debug__ or not 0 <= a.arbol <= a.maximo or a.cota < 2:
        p.error('Activar comprobaciones y usar 0 ≤ árbol ≤ máximo y una cota de al menos 2.')
    comprobar(a.archivo, a.maximo, a.cota, a.arbol)
