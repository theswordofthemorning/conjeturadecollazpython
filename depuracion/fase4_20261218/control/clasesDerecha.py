"""Dos destinos tras dieciséis impares, inversión directa por bloques."""
from argparse import ArgumentParser


def clases(r, lado, cifras):
    # Objetivo Y+3**(18+lado)*t = T^16(3^lado*(x+1)-1).
    y = ((r+1)//65536)*3**(16+lado)-1
    coef = 3**(18+lado)
    v_max = 18+lado+cifras
    k_max = 16+(3**(2+cifras)).bit_length()-1
    potencia = [3**i for i in range(v_max+1)]
    inverso = [pow(2, -k, potencia[-1]) for k in range(k_max+1)]
    hojas = [set() for _ in range(cifras+1)]

    def visitar(k, v, b):
        # Tras v impares invertidos el origen es (2^k objetivo-b)/3^v.
        if v == v_max:
            return
        p = v+1
        a = max(0, p-18-lado)
        c = potencia[p]
        for j in range(k+1, k_max-(v_max-p)+1):
            g = (b << (j-k))+potencia[v]
            delta = (g*inverso[j]-y) % c
            if delta % coef:
                continue
            t = delta//coef
            if (1 << j)*3**(16+lado) <= 65536*c:
                z, resto = divmod(((y+coef*t) << j)-g, c)
                assert not resto and z > 0
                if z < r+589824*t:
                    hojas[a].add(t)
                    continue
            visitar(j, p, g)

    visitar(0, 0, 0)
    return hojas


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--padres", type=int, nargs="+", required=True)
    parser.add_argument("--cifras", type=int, required=True)
    parser.add_argument("--clases", required=True)
    op = parser.parse_args()
    assert 0 <= op.cifras <= 14
    assert set(op.padres) == {65535, 262143, 327679, 458751, 524287}
    print("padre,b,directas,derechas,ambas,union")
    with open(op.clases, "wb") as clases_finales:
        for r in op.padres:
            grupos = [clases(r, h, op.cifras) for h in range(2)]
            marcas = bytearray(1)
            for a in range(op.cifras+1):
                if a:
                    marcas *= 3
                for i, grupo in enumerate(grupos):
                    for t in grupo[a]:
                        marcas[t] |= 1 << i
                ambos = marcas.count(3)
                uno, dos = marcas.count(1), marcas.count(2)
                print(r, a, uno+ambos, dos+ambos, ambos, uno+dos+ambos, sep=",")
            clases_finales.write(marcas)


if __name__ == "__main__":
    main()
