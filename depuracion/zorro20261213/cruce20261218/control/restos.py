"""Construye los antepasados sin invocar Lean. Las potencias se calculan en Z.

Se leen las posiciones comprimidas del trabajo de Banthia en Level/Count/Comparison
y la base independiente producida por cabeceras.cpp.
"""
from argparse import ArgumentParser
from array import array
from collections import Counter
from pathlib import Path
from re import compile as patron
from struct import iter_unpack


MF = 9 * 2**16
PADRES = Path(__file__).resolve().parents[2] / "padres_tres_20261215.txt"


def paquetes(carpeta, nombre):
    paquete = patron(r"private theorem packet\d+ : (.*?) :=\s+"
                     r"(?:Cover|Joint)\.packet([\s\S]*?)\(by decide \+kernel\)")
    hexadecimal = patron("0x([a-fA-F0-9]+)")
    for letra in "ABCDE":
        contenido = (carpeta / (nombre + letra + ".lean")).read_text()
        for indice, datos in paquete.findall(contenido):
            s, n = map(int, indice.split()[-2:])
            assert n == 2187
            partes = hexadecimal.findall(datos)
            cantidad = 3 if nombre.endswith("Pair") else 1
            assert len(partes) in (1, 32*cantidad)
            for j in range(cantidad):
                z = 0
                for parte in partes[32*j:32*(j+1)]:
                    valor = int(parte, 16)
                    assert len(partes) == 1 or valor < 2**4376
                    z = (z << 4376) + valor
                fila = z.to_bytes(8*n, "little")
                for i, (x,) in enumerate(iter_unpack("<Q", fila)):
                    yield s+i+3**12*j, x


def lista(x, g):
    b = 64 // g
    mascara = 2**b - 1
    return [(x >> (b*i)) & mascara for i in range(g)]


def superiores(carpeta, g, k, d):
    nombre = "CompactShort" + ("Pair" if g == 5 else "")
    h = 12 if g == 5 else 13
    columnas = array("Q", [0]) * 3**h
    visitados = bytearray(3**13)
    pot = [pow(2, j, 3**(k+13)) for j in range(950)]
    limite = 950 if g == 5 else 150
    mascara = 2**(64//g)-1
    for i, codigo in paquetes(carpeta, nombre):
        assert not visitados[i]
        visitados[i] = 1
        tope, valor, factor, z = limite, 0, 1, codigo
        for _ in range(g):
            v = z & mascara
            assert v < tope
            tope = v
            valor += factor*pot[v]
            factor *= 3
            z >>= 64//g
        assert valor % 3**(k+13) == 1 + i*3**k
        j = i % (3**h)
        if (codigo & mascara) < d and not columnas[j]:
            columnas[j] = codigo
    assert all(visitados) and all(columnas)
    print("longitud", d, "marcas", g, "verificadas", len(visitados),
          "columnas útiles", len(columnas))
    return columnas


def numerador(posiciones):
    valor = 0
    for j in reversed(posiciones):
        valor = 3*valor + (1 << j)
    return valor


def unir(c, x, w, tablas):
    l, r, d, g, k, base, columnas = tablas[w > 13]
    D, R = l+d, r+g
    h = 2**D*x-3**R*c
    m = 3**(r+k)
    j = (h-3**r)*pow(2**d, -1, m) % m
    assert j%3
    u = base[j*r:(j+1)*r]
    a = numerador(u)
    resto = h-2**d*a-3**r
    assert resto % m == 0
    v = lista(columnas[(resto//m)%len(columnas)], g)
    posiciones = [p+d for p in u] + v
    assert len(posiciones) == R and posiciones[0] < D
    assert all(i>j for i, j in zip(posiciones, posiciones[1:]))
    f = numerador(posiciones)
    assert (f-h) % 3**27 == 0
    t = (2**D*x-f)//3**R
    assert w+2 <= 27-R
    assert t % 3**(27-R) == c % 3**(27-R)
    assert 3**R*t+f == 2**D*x and 2**(D-2*R)*x <= t
    i, residuo = divmod(t-c, 3**(w+2))
    assert not residuo and i>0
    return i, D, R, t


def atajo(n, d):
    cuenta = 0
    for _ in range(d):
        if n % 2:
            n = 3*n+1
            cuenta += 1
        n //= 2
    return n, cuenta


def plazos(n, dias):
    # Verificación suficiente con 7 floor(log₂ n) para ambos relojes.
    # 7 < 10,42818 * 0,69 y 10,42818 = 3 * 3,47606.
    limite = 7*(n.bit_length()-1)
    j, x, p = 0, n, 0
    while x != 1 and j <= limite:
        if x%2:
            p += 1
            x = 3*x+1
        else:
            x //= 2
        j += 1
    assert x == 1 and j <= limite and 3*p <= limite
    if dias:
        assert j >= dias
    return j, p


def muestra(tablas, entradas):
    padres = [int(x.split()[0]) for x in PADRES.read_text().splitlines()]
    assert len(set(padres)) == len(padres) == 6800
    conjunto = set(padres)
    histograma = Counter()
    extremos = Counter()
    origenes = set()
    for y in entradas:
        assert y%2 and 512 < 3*y and y < 512
        plazos(y, 0)
    for r in padres+[0, 1, 2, MF-1, MF//2, 2**16]:
        c, w = atajo(r, 16)
        es_padre = r in conjunto
        for y in entradas:
            x = (3*y+1)//2
            i, d, s, t = unir(c, x, w, tablas)
            k = d+1-((3**(w+s+2)).bit_length()-1)
            b = d-2*s-16
            n = r+MF*i
            assert n not in origenes
            origenes.add(n)
            assert n >= 2**b*x and 2*b >= 16+d
            assert i < 512*2**k and 2*i <= 2**k*x
            assert atajo(n, 16) == (t, w)
            assert atajo(t, d) == (x, s)
            plazos(n, 16+d)
            if es_padre:
                histograma[w, d+16, k] += 1
            else:
                extremos[r] += 1
    print("impares de prueba", *entradas)
    print("peso, fecha T, bits, orígenes distintos, padres")
    for (w, d, k), numero in sorted(histograma.items()):
        print(w, d, k, numero, numero//len(entradas))
    print("otros restos", *sorted(extremos), "ensayos", sum(extremos.values()))
    print("total de orígenes comprobados", len(origenes))


def main():
    opciones = ArgumentParser()
    opciones.add_argument("--comparacion", type=Path, required=True)
    opciones.add_argument("--bases", type=Path, required=True)
    opciones.add_argument("--impares", nargs="+", type=int, required=True)
    args = opciones.parse_args()
    tablas = []
    with args.bases.open("rb") as f:
        for l, r, d, g, k in [(91, 5, 150, 7, 9), (250, 4, 685, 5, 11)]:
            base = f.read(3**(r+k)*r)
            assert len(base) == 3**(r+k)*r
            columnas = superiores(args.comparacion, g, k, d)
            tablas.append((l, r, d, g, k, base, columnas))
        assert not f.read(1)
    muestra(tablas, args.impares)


if __name__ == "__main__":
    main()
