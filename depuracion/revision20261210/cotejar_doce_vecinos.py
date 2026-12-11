"""Coteja los siete defectos de la rampa y sus cotas inferiores por enteros."""
import argparse
from fractions import Fraction
from math import comb

from construir_visita_cuarto import etiqueta

FILAS = [
    ("A", 8,178,1,-1), ("B", 9,411,2,-4), ("E", 7,53,1,-1),
    ("AB",8,207,1,-1), ("AE",8,198,1,2), ("BE",9,138,1,-1), ("ABE",9,297,2,-1),
]
DISTANCIAS = [(0,"C"), (2,"A"), (4,"B"), (5,"B"), (8,"E"), (9,"E")]
ATIPICOS = (1,3,6,7,10,11,12)


def probar(b):
    for faltan, h, resto, g, d in FILAS:
        modulo = 2**h
        u0 = (resto * pow(3**(2*b-1), -1, modulo)) % modulo
        for u in (u0+modulo, u0+2*modulo):
            m = 8**b*u-5
            v = 3**(2*b-1)*u
            grupos = {}
            for dist, grupo in DISTANCIAS:
                y, q = etiqueta(m-dist, 3*b)
                modelo = {"C":(3*v-5,1), "A":(3*v-7,1), "B":(3*v-10,1), "E":(v-5,0)}
                assert (y, q-2*b+1) == modelo[grupo]
                sitio, peso = etiqueta(m-dist, 3*b+h)
                if grupo in grupos:
                    assert grupos[grupo] == (sitio,peso)
                grupos[grupo] = sitio,peso
            assert len(set(grupos.values())) == 2
            assert "".join(l for l in "ABE" if grupos[l] != grupos["C"]) == faltan
            (x,p),(y,q)=sorted(set(grupos.values()),key=lambda e:e[1])
            assert (q-p,y-3**(q-p)*x) == (g,d)
    print(f"b={b}: siete prefijos, doce cotejos de semillas por fila.")


def cotas(b):
    # Sustituir exp(-z) por 2^(-piso(z)) agranda cada error.
    error = Fraction(1, 2**(9*b//400))
    for d in ATIPICOS:
        _, peso = etiqueta(-5-d, 3*b)
        diferencia = peso-2*b
        error += Fraction(2, 2**(diferencia**2//(4*b)))
    print(f"b={b}; cota de errores de descenso y siete vecinos < "
          f"{1+(10**10*error).__floor__()} / 10^10.")
    for faltan,h,_,g,_ in FILAS:
        assert 9**b > 8**b * 2**h
        n = 2*b-h
        j_min = (n-g)//2+1
        j_max = (n+g)//2
        q = Fraction(sum(comb(n,j) for j in range(j_min,j_max+1)), 2**n)
        cota = q/2**h-error
        print(f"  {faltan}: al menos {(10**6*cota).__floor__()} por millón.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bloques", type=int, nargs="+", required=True)
    p.add_argument("--cota", type=int, required=True)
    args = p.parse_args()
    if min(args.bloques) < 3 or args.cota < 54:
        p.error("Se requieren b≥3 para los modelos y b≥54 para el margen de nueve pasos.")
    for b in args.bloques:
        probar(b)
    cotas(args.cota)
