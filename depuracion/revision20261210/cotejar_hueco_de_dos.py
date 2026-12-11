"""Verifica el patrón de seis grupos y la ley residual tras catorce pasos."""
import argparse

from construir_visita_cuarto import etiqueta
from cotejar_cola_cigarras import por_estados


def verificar(b, h):
    modulo = 2**14
    v_resto = (909 * pow(9**b, -1, modulo)) % modulo
    fallos = 0
    for k in range(2**h):
        u = v_resto + modulo*k
        m = 8**b*u-5
        x, p = etiqueta(m, 3*b+14)
        interior = None
        for j in range(6):
            y, q = etiqueta(m+5-2**(b+j), 3*b+14)
            if j in (2,3):
                assert (y,q) == (3*x-1,p+1)
                interior = y
            else:
                assert (y,q) == (x,p)
        fin_x, peso_x = etiqueta(x, h)
        fin_y, peso_y = etiqueta(interior, h)
        fallos += (fin_x,peso_x) != (fin_y,peso_y+1)
    assert fallos == 2**h - por_estados(1, -1, h)[0]
    if h:
        assert fallos == 2**h - por_estados(2,-1,h-1)[0] - por_estados(0,1,h-1)[0]
    print(f"b={b}, u≡{v_resto} (mod 16384), {fallos}/{2**h} prolongaciones "
          f"mantienen el hueco {h} pasos después del prefijo.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bloques", type=int, nargs="+", required=True)
    p.add_argument("--horizontes", type=int, nargs="+", required=True)
    args = p.parse_args()
    if min(args.bloques) < 3 or min(args.horizontes) < 0:
        p.error("Se requieren b≥3 y horizontes no negativos.")
    for b in args.bloques:
        for h in args.horizontes:
            verificar(b,h)
