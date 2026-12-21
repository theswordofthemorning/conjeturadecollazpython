"""F4-60. La consulta por residuo se contrasta con las dos paridades de T."""
from argparse import ArgumentParser


def paso(n):
    return n//2 if n%2 == 0 else (3*n+1)//2


def prueba(base, paso_padre, ancho, final):
    marcas = [0]*final
    maximo = 0
    for t in range(2**ancho):
        x = n = base+paso_padre*t
        w = veces = 0
        for j in range(final):
            y = paso(x)
            b = x%2
            w += b
            dos = b*(y%2)
            assert dos == (x%4 == 3)
            marcas[j] += dos
            veces += dos
            assert 2*w <= j+2+veces
            x = y
            if x == 1:
                maximo = max(maximo, j+1)
                break
        else:
            raise ValueError((t, x, final))
    return marcas, maximo


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--base", type=int, required=True)
    p.add_argument("--paso", type=int, required=True)
    p.add_argument("--bits", type=int, required=True)
    p.add_argument("--fin", type=int, required=True)
    op = p.parse_args()
    assert min(op.base,op.paso,op.fin) > 0 and 0 <= op.bits <= 24
    marcas, ultimo = prueba(op.base, op.paso, op.bits, op.fin)
    print("base", op.base, "paso", op.paso, "bits", op.bits, "última llegada", ultimo)
    print("fecha,marca")
    for j in (6*op.bits,8*op.bits,12*op.bits,16*op.bits,20*op.bits,
              24*op.bits,32*op.bits,max(i for i,m in enumerate(marcas) if m)):
        if j < len(marcas):
            print(j,marcas[j],sep=",")
