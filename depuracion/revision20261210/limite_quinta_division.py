"""Une los residuos ternarios del primer cruce para las raíces que llegan a −5."""
import argparse
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import sys

from cotejar_fases import paso

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "revision20261209"))
from visitas_una_division import cola, cruces


def indices(tope, plazo, resto_candidato):
    if resto_candidato:
        yield 0, 5, resto_candidato
    for z in range(7, tope+1, 2):
        x, q, i = -z, 0, 0
        vistos = set()
        while x not in (-1, -5, -17) and x not in vistos:
            if i >= plazo:
                raise ValueError(f"Origen {z} sin clasificar en {plazo} pasos.")
            vistos.add(x)
            q += x%2
            i += 1
            x = paso(x)
        if x == -5 and q%2 == 0:
            d = i-3*(q//2)
            r = ((5+resto_candidato)*pow(2, d, 3)-z)%3
            assert d >= 1 and z <= 5*2**d
            if r:
                yield d, z, r


def calcular(tope, plazo, impares, potencia, reloj, resto_candidato=0):
    if min(tope, plazo, impares, potencia, reloj) < 1 or 2**reloj < 3**impares:
        raise ValueError("Se requieren cotas positivas y un reloj que cubra el corte de impares.")
    grupos = defaultdict(list)
    # Cola de raíces enteras. Para los impares positivos >tope impar:
    # suma 1/z² <= (1/2) integral desde tope de 1/x², por comparación en intervalos de dos.
    ultimo_impar = tope if tope%2 else tope-1
    error_raices = Fraction(30, ultimo_impar)
    coef = (0, Fraction(3, 5), Fraction(12, 5))
    for d, z, r in indices(tope, plazo, resto_candidato):
        if d <= potencia:
            grupos[d,r].append(z)
        else:
            error_raices += coef[r]/4**d
    n = 3**(impares-1)
    mascara = bytearray(n)
    error_cruces = Fraction(0)
    for (d,r), raices in sorted(grupos.items()):
        clases = cruces(d, impares, r)
        error = min(coef[r]/4**d, cola(d, impares, reloj, r))
        error_cruces += len(raices)*error
        for s, restos in enumerate(clases):
            if not restos:
                continue
            modulo = 3**(s-1)
            inv = pow(2**d, -1, modulo)
            marca = bytes([1])*(n//modulo)
            # Todas las palabras de una misma raíz se proyectan en el mismo m/3.
            for z in raices:
                for y in restos:
                    num = y-(5+resto_candidato)*2**d+z
                    assert num%3 == 0
                    a = (num//3*inv)%modulo
                    mascara[a::modulo] = marca
    tachados = mascara.count(1)
    superior = 1-Fraction(tachados,n)
    inferior = max(Fraction(0), superior-error_cruces-error_raices)
    print(f"Clases visitadas {tachados}/{n}; raíces incluidas {sum(map(len,grupos.values()))}.")
    print(f"Colas por millón, raíces ≤{-(-error_raices*10**6//1)}, "
          f"cruces ≤{-(-error_cruces*10**6//1)}.")
    print(f"Primera visita en la quinta división, límite por millón: "
          f"{inferior*10**6//1} a {-(-superior*10**6//1)}.")
    return inferior, superior


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for nombre in ("tope", "plazo", "impares", "potencia", "reloj"):
        p.add_argument("--"+nombre, required=True, type=int)
    p.add_argument("--resto-candidato", choices=(0, 1, 2), type=int, default=0)
    a = p.parse_args()
    calcular(a.tope, a.plazo, a.impares, a.potencia, a.reloj, a.resto_candidato)
