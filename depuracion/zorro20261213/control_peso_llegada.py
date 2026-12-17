"""Unicidad del peso por llegada y cota cúbica sobre listas de fechas."""
import argparse
from collections import Counter, defaultdict

from control_regreso_total import exigir, paso
from red_finita import indice_exterior


def cubo(cantidades, tope):
    total = sum(cantidades.values())
    if not total:
        return
    centro = (2*sum(i*n for i, n in cantidades.items())+total)//(2*total)
    momento = sum((i-centro)**2*n for i, n in cantidades.items())
    exigir(max(cantidades.values()) <= tope, (cantidades, tope))
    exigir(total**3 <= 64*tope**2*(total+momento), (cantidades, centro))


def revisar(h):
    N = 2**h
    valores = list(range(N, 2*N))
    tres = [1]*N
    ocasiones = defaultdict(Counter)
    maximo = grupos = choques = 0
    for i in range(h+1):
        pesos = {}
        frecuencias = Counter()
        primero = {}
        for j, y in enumerate(valores):
            x = N+j
            z = tres[j]
            exigir(z*N <= 2**i*y < 3*z*N, (x, y, i, z))
            exigir(pesos.setdefault(y, z) == z, (i, x, y))
            resto = 2**i*y-z*x
            t = 1 if resto < z else 2**((resto//z).bit_length()-1)
            clave = y, t
            frecuencias[clave] += 1
            exigir(x < primero.setdefault(clave, x)+2*t, (x, y, i, t))
            if indice_exterior(N, y) is not None:
                ocasiones[clave][i] += 1
            tres[j] *= 3**(y % 2)
            valores[j] = paso(y)
        grupos += len(pesos)
        choques += N-len(pesos)
        maximo = max(maximo, max(frecuencias.values()))
    for (_, t), fechas in ocasiones.items():
        cubo(fechas, 2*t)
    print(h, grupos, choques, maximo, len(ocasiones))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchos", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if min(args.anchos) < 0:
        parser.error("El ancho debe ser natural")
    print("h grupos_fecha_valor llegadas_repetidas máximo_por_banda listas_exteriores")
    for h in args.anchos:
        revisar(h)


if __name__ == "__main__":
    main()
