"""Los tres mapas incluyen la división inmediata. La misma palabra puede tener raíces distintas."""
from argparse import ArgumentParser
from fractions import Fraction


def ciclo(a, signo, inicio, tope):
    n = inicio
    valores, bits = [], []
    for _ in range(tope):
        valores.append(n)
        bits.append(n%2)
        n = (a*n+signo)//2 if n%2 else n//2
        if n == inicio:
            break
    else:
        raise ValueError("No se verificó retorno al origen en el tope propuesto")
    return valores, bits


def raiz(a, signo, bits):
    c = 0
    for i, impar in enumerate(bits):
        if impar:
            c = a*c + signo*2**i
    return Fraction(c, 2**len(bits)-a**sum(bits))


def contraste(tope):
    for a, signo, n in [(3, -1, 1), (3, -1, 5), (3, -1, 17),
                        (5, 1, 13), (5, 1, 17), (3, 1, 1)]:
        valores, bits = ciclo(a, signo, n, tope)
        assert raiz(a, signo, bits) == n
        print("mapa", a, signo, "vuelta", *valores, n)
        print("palabra", "".join(map(str, bits)), "pasos", len(bits), "impares", sum(bits),
              "raíz de la misma palabra en 3x+1", raiz(3, 1, bits))
        for j, x in enumerate(valores):
            letra = bits[j:]+bits[:j]
            assert raiz(a, signo, letra) == x
            if a == 5:
                respuesta = raiz(3, 1, letra)
                print("  inicio rotado", x, "raíz", respuesta)
                assert 2**len(letra) > 5**sum(letra)
                assert respuesta > 0 and respuesta.denominator != 1
            if signo == -1:
                assert 2**len(letra)<3**sum(letra) and raiz(3, 1, letra) == -x


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--tope", type=int, required=True)
    contraste(p.parse_args().tope)
