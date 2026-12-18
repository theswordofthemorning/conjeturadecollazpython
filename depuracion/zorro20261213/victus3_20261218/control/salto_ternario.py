"""Huellas exactas a reloj fijo con trits adicionales. Contraste por dos caminos."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb


def por_posiciones(r, d, modulo):
    """El último impar ocurre exactamente en d, salvo la palabra vacía."""
    if r == 0:
        return Counter({0: 1}) if d == 0 else Counter()
    if d < r:
        return Counter()
    recuento = Counter()
    inversas = [pow(2, -i, modulo) for i in range(d + 1)]
    for previas in combinations(range(1, d), r - 1):
        valor = 0
        for pos in reversed((*previas, d)):
            valor = (inversas[pos] + 3 * valor) % modulo
        recuento[valor] += 1
    assert recuento.total() == comb(d - 1, r - 1)
    return recuento


def por_fuentes(r, d, modulo):
    """Se construye cada palabra avanzando en la clase de su origen impar."""
    if d == 0:
        return Counter({0: 1}) if r == 0 else Counter()
    inv = pow(2, -d, modulo)
    p = 3**r
    recuento = Counter()
    for x in range(1, 1 << d, 2):
        w = 0
        y = x
        for _ in range(d):
            if y % 2:
                y = 3*y + 1
                w += 1
            y //= 2
        if w == r:
            recuento[(y - p * x * inv) % modulo] += 1
    return recuento


def construir(maximo, extras):
    for m in extras:
        total = casos = 0
        huella = sha256()
        for r in range(maximo + 1):
            mod = 3**(r+m)
            anteriores = Counter()
            for d in range(maximo + 1):
                base = por_posiciones(r, d, mod)
                assert base == por_fuentes(r, d, mod)
                nuevos = por_posiciones(r+1, d+1, mod)
                quitar = pow(3, r, mod) * pow(2, -d-1, mod)
                trasladados = Counter({(w-quitar) % mod: n for w, n in nuevos.items()})
                assert trasladados == base + anteriores
                anteriores = trasladados
                total += base.total()
                casos += 1
                for y, k in sorted(base.items()):
                    huella.update(f"{r},{d},{y},{k}\n".encode("ascii"))
        assert total == 1 << maximo
        print(m, casos, total, huella.hexdigest())


if __name__ == "__main__":
    a = ArgumentParser()
    a.add_argument("--maximo", type=int, required=True)
    a.add_argument("--extras", type=int, nargs="+", required=True)
    args = a.parse_args()
    if not 0 <= args.maximo <= 20 or min(args.extras) < 0:
        a.error("Se requiere un máximo de 0 a 20 y precisiones extra no negativas")
    print("extra pares_r_d palabras sha256")
    construir(args.maximo, args.extras)
