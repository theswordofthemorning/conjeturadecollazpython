"""Palabras de longitud mínima para llegar a 2 con k impares en F."""
from argparse import ArgumentParser


def buscar(limite, exceso):
    # F invierte con 2v o con (2v+1)/3, si es entero.
    pendientes = {k for k in range(1, limite+1)}
    capa = [(2, 0)]
    for d in range(limite+exceso+1):
        por_peso = {}
        siguiente = []
        for x, k in capa:
            if k in pendientes and x % 2:
                por_peso.setdefault(k, []).append(x)
            if k >= limite:
                continue
            if d-k < exceso:
                siguiente.append((2*x, k))
            if x % 3 == 1:
                siguiente.append(((2*x+1)//3, k+1))
        for k, origenes in sorted(por_peso.items()):
            assert len(origenes) == len(set(origenes))
            pendientes.remove(k)
            yield k, d, min(origenes), len(origenes)
        if not pendientes:
            return
        capa = siguiente
    assert not pendientes, sorted(pendientes)


def evaluar(k, d, m):
    a = 0
    while 3**(k+a) < 2**(d+a):
        a += 1
    assert 2*3**(k+a) < 3*2**(d+a)
    # Al añadir el bit final cero se exige (Z+1)/2^a en esta clase.
    v = (1-m)*pow(3**a, -1, 2**(d+1)) % 2**(d+1)
    if v == 0:
        v = 2**(d+1)
    z = 2**a*v-1
    sitio, resto = divmod(3**k*(3**a*v-1+m), 2**d)
    assert resto == 0 and sitio > 2 and sitio % 2 == 0
    y = 2**k*(sitio//2//3**k)-1
    assert 0 < y < z and sitio//2 % 3**k == 0
    return a, z, sitio-2, y


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--impares", type=int, required=True)
    p.add_argument("--exceso", type=int, required=True)
    op = p.parse_args()
    assert 1 <= op.impares <= 22 and 1 <= op.exceso <= 22
    print("k,d,m,empates,a,Z,V,y")
    for k, d, m, n in sorted(buscar(op.impares, op.exceso)):
        print(k, d, m, n, *evaluar(k, d, m), sep=",")


if __name__ == "__main__":
    main()
