"""Criba de todos los miembros hasta un techo con un reloj por tamaño y otro fijo."""

import argparse

from ventana_familias import ruta


def cribar(r, X, J, tope):
    previos = {}
    pendientes = set()
    ilimitado = set()
    demora = (0, 0)
    for n in range(r, X+1, 96):
        sitios = ruta(n, tope)
        if n > r:
            h = n.bit_length()-1
            i = next(i for z, i in sitios.items() if previos.get(z, J+1) <= J)
            if i > h:
                pendientes.add(n)
                demora = max(demora, (i-h, n))
                if next(i for z, i in sitios.items() if z in previos) > h:
                    ilimitado.add(n)
        for z, j in sitios.items():
            if z not in previos or j < previos[z]:
                previos[z] = j
    return pendientes, ilimitado, demora


def inverso(r, X, J):
    """En orden descendente, marcar los orígenes ya visitados desde un menor."""
    destinos = {}
    resueltos = set()
    for n in range(X-(X-r) % 96, r-1, -96):
        x = n
        nuevos = set()
        for i in range(max(n.bit_length(), J+1)):
            if i <= J:
                resueltos.update(destinos.pop(x, ()))
            if 2**i <= n:
                nuevos.add(x)
            x = (x+int(x % 2)*(2*x+1)) >> 1
        for z in nuevos:
            destinos.setdefault(z, []).append(n)
    return set(range(r+96, X+1, 96))-resueltos


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--hasta", type=int, required=True)
    argumentos.add_argument("--menor", type=int, required=True)
    argumentos.add_argument("--tope", type=int, required=True)
    opciones = argumentos.parse_args()
    X, J, tope = opciones.hasta, opciones.menor, opciones.tope
    if not __debug__ or X < 96 or J < 68 or tope < 1:
        raise ValueError("Se requieren aserciones, techo ≥96, reloj ≥68 y tope positivo")
    total = libres = 0
    maximo = (0, 0)
    print("r miembros_sin_cabecera pendientes pendientes_reloj_menor_libre espera_extra_maxima n")
    for r in range(1, 97):
        pendientes, ilimitado, demora = cribar(r, X, J, tope)
        assert ilimitado <= pendientes == inverso(r, X, J)
        print(r, (X-r)//96, len(pendientes), len(ilimitado), *demora)
        total += len(pendientes)
        libres += len(ilimitado)
        maximo = max(maximo, demora)
    print(f"X={X}, J={J}, h=parte entera del logaritmo binario del mayor")
    print(f"Sin cabeceras {X-96}, pendientes {total}, con reloj menor libre {libres}")
    print(f"Mayor espera adicional y último ejemplo {maximo}")


if __name__ == "__main__":
    ejecutar()
