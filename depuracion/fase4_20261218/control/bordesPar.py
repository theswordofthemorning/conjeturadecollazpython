"""Control de bandas para las órbitas nacidas debajo de r."""
from argparse import ArgumentParser


def imagen(t):
    return t//2 if t % 2 == 0 else (3*t+1)//2


def orbitas(r):
    cerrados = {1, 2}
    for z in range(3, r):
        x = z
        pendiente = set()
        while x not in cerrados:
            assert x not in pendiente, (z, x)
            pendiente.add(x)
            x = imagen(x)
        cerrados.update(pendiente)
    return cerrados


def alturas(r):
    # Se inserta la imagen de todos los puntos nuevos, con otro orden y
    # otra expresión para la rama impar.
    nuevos = set(range(1, r))
    usados = set()
    while nuevos:
        usados.update(nuevos)
        nuevos = {x//2 + (x % 2)*(x+1) for x in nuevos} - usados
    return usados


def intervalos(r, cierre):
    k = 0
    extremo = max(cierre)
    hallados = set()
    while (r+1)*3**k - 2**k <= extremo:
        hallados.update((k, y) for y in range((r+1)*3**k-2**k, (r+1)*3**k)
                        if y in cierre)
        k += 1
    return hallados


def por_sitio(r, sitios):
    filas = set()
    for y in sitios:
        if y < r:
            continue
        h = 0
        centro = r+1
        while centro <= y:
            centro *= 3
            h += 1
        if centro-y <= 2**h:
            filas.add((h, y))
    return filas


def mostrar(r):
    valores = orbitas(r)
    assert valores == alturas(r)
    posibles = intervalos(r, valores)
    assert posibles == por_sitio(r, valores)
    assert len(posibles) <= 1
    h, y = min(posibles, default=(-1, -1))
    print(r, len(valores), max(valores), len(posibles), h, y, sep=",")


def especial():
    x = 459759
    peso = 0
    for _ in range(22):
        peso += x % 2
        x = imagen(x)
    assert x == 3*524287+2 and peso == 15
    assert 0 < 459759 < 524287 and 2**38 < 589824*3**12
    assert 3*589824*3**12 == 2**16*3**peso
    assert 2**38 == 2**22 * 2**16
    y = 524287
    for _ in range(16):
        y = imagen(y)
    assert y not in orbitas(524287)


def primera_bajada(r):
    veces = 0
    mayor = inicio = 0
    for z in range(2, r):
        d = 0
        x = z
        while x >= z:
            d += 1
            veces += 1
            x = imagen(x)
        if d > mayor:
            mayor = d
            inicio = z
    return veces, mayor, inicio


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--padres", nargs="+", type=int, required=True)
    op = parser.parse_args()
    print("padre,valores,maximo,impactos,h,valor")
    for r in op.padres:
        if r not in (65535, 262143, 327679, 458751, 524287):
            parser.error("Se requieren padres de peso 16 de la lista original.")
        if r == 65535:
            assert primera_bajada(r) == (227750, 135, 35655)
        if r == 524287:
            especial()
        mostrar(r)


if __name__ == "__main__":
    main()
