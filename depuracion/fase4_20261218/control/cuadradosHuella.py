"""Segundo cálculo de los techos, por el último valor antes del cruce."""
from argparse import ArgumentParser


def main():
    parser = ArgumentParser(description=__doc__)
    for nombre in ("tritos", "corte", "unidad", "pares"):
        parser.add_argument("--"+nombre, type=int, required=True)
    op = parser.parse_args()
    print(op.tritos, op.corte, op.unidad, op.pares)
    limite = op.unidad*3**op.tritos
    potencia = 2**op.corte
    for d in reversed(range(op.corte+1)):
        triple, j = 1, 0
        while triple <= potencia:
            triple *= 3
            j += 1
        print(d, j)
        a = potencia*potencia*op.unidad
        fila = []
        for _ in range(j+2):
            q, r = divmod(a, triple*triple)
            if q >= limite:
                q, r = limite, 0
            # Se recorre esta fila de derecha a izquierda.
            fila.append((q, q+int(r > 0)))
            if triple == 1:
                a *= 9
            else:
                triple //= 3
        for bajo, alto in reversed(fila):
            print(bajo, alto)
        potencia //= 2


if __name__ == "__main__":
    main()
