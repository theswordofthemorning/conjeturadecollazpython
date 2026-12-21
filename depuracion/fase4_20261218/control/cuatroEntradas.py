"""Encuentros sin el patrón 100 y su cruce con las cribas de F4-57 y F4-76."""
from argparse import ArgumentParser
from collections import defaultdict
from csv import reader
from pathlib import Path


def orbita(x, fecha):
    salida = [(x, 0)]
    for _ in range(fecha):
        y, w = salida[-1]
        salida.append(((3*y+1)//2 if y % 2 else y//2, w+y % 2))
    return salida


def comprobar(d, w, x, y, vecinos):
    camino = orbita(x, d)
    assert camino[d] == (y, w)
    palabra = "".join(str(z % 2) for z, _ in camino[:-1])
    assert "100" not in palabra
    assert all(3**a > 2**i for i, (_, a) in enumerate(camino) if i) == (d == 34)
    for b in vecinos:
        viajero = orbita(x-b, d)
        assert viajero[d] == (y, w)
        assert all(z != t for (z, _), (t, _) in zip(camino[:-1], viajero[:-1]))
        if d == 34:
            assert viajero[5] == (4755062783, 2)
    return camino


def umbral(j):
    return 4961*j//7863 + 1


def extender(j, w, a, pide, bit):
    exige = pide or w == umbral(j)
    if (exige and a == 1 and bit == 0) or w+bit < umbral(j+1):
        return None
    return w+bit, 2 if bit else 3-a, exige and a == 2


def directa(fecha, w, r, fin):
    tabla = {(w, r, False): 1}
    for j in range(fecha, fin):
        nueva = defaultdict(int)
        for estado, n in tabla.items():
            for bit in (0, 1):
                sig = extender(j, *estado, bit)
                if sig is not None:
                    nueva[sig] += n
        tabla = nueva
    return sum(tabla.values())


def inversa(fecha, w, r, fin):
    # Por el signo que efectivamente da el sufijo, con signo final 1.
    tabla = {(v, a, 1): 1 for v in range(umbral(fin), fin+1) for a in (1, 2)}
    for j in range(fin-1, fecha-1, -1):
        nueva = defaultdict(int)
        for (v, b, f), n in tabla.items():
            for bit, a in [(0, 3-b)] + ([(1, 1), (1, 2)] if b == 2 else []):
                s = f if a == 2 else bit
                if v-bit <= j and (v-bit+s-1)*7863 > 4961*j:
                    nueva[v-bit, a, s] += n
        tabla = nueva
    return tabla[w, r, 1] + tabla[w, r, 0]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--fecha", type=int, required=True)
    parser.add_argument("--ternaria", type=Path, required=True)
    op = parser.parse_args()
    if op.fecha < 34:
        parser.error("La fecha debe ser al menos 34.")
    comprobar(32, 20, 3680763897, 2988155504, [1])
    x = 16906889895
    camino = comprobar(34, 22, x, 30882430712, [1, 2, 3])
    estado = (11, 1, False)
    for j in range(16, 34):
        sitio, peso = camino[j]
        assert estado[:2] == (peso, sitio % 3)
        estado = extender(j, *estado, sitio % 2)
    assert estado == (22, 2, False)
    antes = directa(16, 11, 1, op.fecha)
    ganadas = directa(34, 22, 2, op.fecha)
    assert 0 < ganadas <= antes
    assert ganadas == inversa(34, 22, 2, op.fecha)
    assert antes == inversa(16, 11, 1, op.fecha)
    with op.ternaria.open() as datos:
        filas = reader(datos)
        assert next(filas)[-1] == "hasta_12"
        padres = {int(r[0]): int(r[-1]) for r in filas}
    assert len(padres) == 6800
    print("padre,t0,antes_binarias,ganadas_binarias,antes_mixtas,ganadas_mixtas,total_mixtas")
    cuenta = 0
    for r, cubiertas in sorted(padres.items()):
        if (x-r) % 65536:
            continue
        cuenta += 1
        t = (x-r)//65536 * pow(9, -1, 2**18) % 2**18
        assert (r + 589824*t - x) % 2**34 == 0
        assert r + 589824*t >= x
        libres = 3**12 - cubiertas
        print(r, t, antes, ganadas, antes*libres, ganadas*libres, 2**(op.fecha-16)*3**12, sep=",")
    assert cuenta == 5


if __name__ == "__main__":
    main()
