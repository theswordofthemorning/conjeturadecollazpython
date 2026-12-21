"""Busca el primer encuentro con un origen menor y reloj del socio acotado."""
from argparse import ArgumentParser


def anterior(z, techo):
    if z%3 == 2 and (2*z-1)//3 != techo:
        yield (2*z-1)//3
    if 2*z != techo:
        yield 2*z


def buscar(n, pasos, limite):
    umbrales = [n*3**k//2**k for k in range(limite+1)]
    nodos = 0

    def subir(z, k, prohibido):
        nonlocal nodos
        nodos += 1
        if z < n:
            return z, limite-k
        if k == 0 or z >= umbrales[k] or z%3 == 0:
            return None
        for u in anterior(z, prohibido):
            resultado = subir(u, k-1, 0)
            if resultado is not None:
                return resultado
        return None

    y, x = 0, n
    for j in range(pasos+1):
        # Si ya se visitó el sitio anterior, el encuentro fue más temprano.
        testigo = subir(x, limite, y)
        if testigo is not None:
            m, k = testigo
            z = m
            for _ in range(k):
                z = (3*z+1)//2 if z%2 else z//2
            assert z == x and 0 < m < n
            return j, x, k, m, nodos
        y, x = x, (3*x+1)//2 if x%2 else x//2
    return None


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--pasos", type=int, required=True)
    p.add_argument("--socio", type=int, required=True)
    op = p.parse_args()
    assert op.n > 1 and op.pasos >= 0 and 0 <= op.socio < 900
    print("origen", op.n, "pasos de T", op.pasos, "máximo del socio", op.socio)
    print("fecha,valor,pasos_socio,socio,nodos")
    resultado = buscar(op.n, op.pasos, op.socio)
    if resultado is None:
        print("sin encuentro en el rectángulo")
    else:
        print(*resultado, sep=",")
