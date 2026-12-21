"""Primer t con bandas libres por clausura de las órbitas menores."""
from argparse import ArgumentParser
from pathlib import Path


def avanzar(y):
    return (3*y+1)//2 if y % 2 else y//2


def destino(x):
    w = 0
    for _ in range(16):
        w += x % 2
        x = avanzar(x)
    return x, w


def resolver(padres, tope):
    paso = 589824
    limite = paso * (tope+1)
    bajos = bytearray(2*limite)
    altos = set()
    siguiente = 1
    mayor = 0

    def usado(x):
        return bajos[x] if x < len(bajos) else x in altos

    respuesta = {}
    pendientes = padres
    for t in range(tope+1):
        nuevos = []
        for r in pendientes:
            origen = r+paso*t
            # Se añaden todos los orígenes todavía pendientes por debajo
            # del representante, aunque se salten padres por el camino.
            for z in range(siguiente, origen):
                y = z
                while not usado(y):
                    if y < len(bajos):
                        bajos[y] = 1
                    else:
                        altos.add(y)
                    mayor = max(mayor, y)
                    y = avanzar(y)
            siguiente = origen
            x, w = destino(origen)
            centro, ancho = x+1, 1
            while centro-ancho <= mayor:
                if any(usado(y) for y in range(centro-ancho, centro)):
                    nuevos.append(r)
                    break
                centro *= 3
                ancho *= 2
            else:
                respuesta[r] = t, origen, x, w
        pendientes = nuevos
        if not pendientes:
            break
    if pendientes:
        raise ValueError(f"Quedan {len(pendientes)} padres.")
    return respuesta


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--padres", type=Path, required=True)
    parser.add_argument("--hasta", type=int, required=True)
    op = parser.parse_args()
    if op.hasta < 0:
        parser.error("El último parámetro debe ser natural.")
    padres = sorted(int(s.split()[0]) for s in op.padres.read_text().splitlines())
    assert len(padres) == len(set(padres)) == 6800
    tabla = resolver(padres, op.hasta)
    print("padre,primer_t,representante,destino16,peso16")
    for r in padres:
        print(r, *tabla[r], sep=",")


if __name__ == "__main__":
    main()
