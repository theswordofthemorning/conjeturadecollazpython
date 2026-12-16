"""Pruebas finitas de transporte físico, identificación y comparación de colores."""
from argparse import ArgumentParser
from collections import Counter
from math import gcd


def camino(n, pasos):
    vistos = {n}
    for _ in range(pasos):
        n = (3*n+1)//2 if n % 2 else n//2
        vistos.add(n)
    return vistos


def impar(n):
    return n//(n & -n)


def banda(limite):
    marcados = set()
    cargas = Counter()
    for n in range(1, limite+1):
        t = int(n % 3 == 0)
        x = n if not t else 4*n+(n & -n)
        j = next(i for i in range(1, 5) if (x << i) % 9 in (4, 7))
        y = ((x << j)-1)//3
        assert y % 2 and y % 3 and y <= 36*limite
        k = 1
        while (y << k) % 3 != 1 or (y << k) < 3*(72*limite-1)+1:
            k += 1
        u = ((y << k)-1)//3
        b = (u+1)//2
        assert 36*limite <= b < 144*limite and u == 2*b-1
        marca = (b, 4*t+j-1)
        assert marca not in marcados
        marcados.add(marca)
        cargas[b] += 1
        # Decodificar únicamente a partir de la marca.
        v, f = marca
        a = impar(3*(2*v-1)+1)
        z = (3*a+1) >> (f % 4+1)
        assert n == (z if f < 4 else (z-(z & -z))//4)
        pasos = 3*limite.bit_length()+16
        assert camino(n, pasos) & camino(u, pasos)
    assert max(cargas.values()) <= 8
    print('Orígenes, destinos y distribución de cargas', limite, len(cargas),
          sorted(Counter(cargas.values()).items()))


def rotar(x, j, n):
    return (x >> j) | ((x & ((1 << j)-1)) << (n-j))


def mallas(tope):
    casos = perfiles = 0
    # Aproximantes racionales de ejemplo y los dos errores extremos ±1/q².
    for p, q in ((7, 12), (17, 29), (29, 50)):
        assert gcd(p, q) == 1
        for l in range(2, tope+1):
            n = l*q*q
            unidad = (1 << (n//l))-1
            plantillas = [unidad*sum(1 << (i*(n//l)) for i in range(l) if m >> i & 1)
                          for m in range(2**l)]
            for signo in (-1, 0, 1):
                paso = l*(p*q+signo)
                errores = [(g ^ rotar(g, paso, n)).bit_count() for g in plantillas]
                for f in plantillas:
                    masa = f.bit_count()
                    r = (f ^ rotar(f, 1, n)).bit_count()//2
                    if masa == 0 or 2*masa > n or 12*r > q:
                        continue
                    perfiles += 1
                    suma = sum((f ^ rotar(f, j*paso % n, n)).bit_count() for j in range(q))
                    assert 4*suma >= q*masa
                    for g, error in zip(plantillas, errores):
                        distancia = (f ^ g).bit_count()
                        assert 2*suma <= 4*q*distancia+q*(q-1)*error
                        assert masa <= 8*distancia+2*q*error
                        casos += 1
    print('Perfiles y comparaciones en mallas', perfiles, casos)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--limites', type=int, nargs='+', required=True)
    p.add_argument('--celdas', type=int, required=True)
    args = p.parse_args()
    for limite in args.limites:
        banda(limite)
    mallas(args.celdas)
