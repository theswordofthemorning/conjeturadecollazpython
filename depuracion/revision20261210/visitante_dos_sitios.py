"""Visitante impar mínimo en saltos hasta algún X_j, para n = 3 mod 4."""

from argparse import ArgumentParser


def primer_visitante(n, plazo):
    if n <= 1 or n % 4 != 3 or plazo < 0:
        raise ValueError("Se requiere n positivo igual a 3 mod 4 y plazo no negativo.")
    # Tras r saltos inversos el valor aumentado es al menos (2/3)^r (x+1).
    topes = [(n * 3**r) // 2**r - 1 for r in range(plazo + 1)]
    capa = []
    sitio = n
    j = 0
    while sitio <= topes[plazo]:
        capa.append((sitio, j, ()))
        sitio = 4 * sitio + 1
        j += 1
    for b in range(1, plazo + 1):
        siguientes = []
        tope = topes[plazo - b]
        for x, j, camino in capa:
            if x % 3 == 0:
                continue
            a = 3 - x % 3
            padre = ((x << a) - 1) // 3
            while padre <= tope:
                palabra = camino + (a,)
                if padre < n:
                    return padre, j, palabra
                siguientes.append((padre, j, palabra))
                padre = 4 * padre + 1
                a += 2
        capa = siguientes
        if not capa:
            break
    return None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("plazo", type=int)
    args = parser.parse_args()
    resultado = primer_visitante(args.n, args.plazo)
    if resultado is None:
        print("Sin visitante en el plazo indicado.")
    else:
        menor, indice, exponentes = resultado
        print("Origen menor:", menor, "Índice j:", indice)
        print("Exponentes desde el menor hasta X_j:", *reversed(exponentes))
