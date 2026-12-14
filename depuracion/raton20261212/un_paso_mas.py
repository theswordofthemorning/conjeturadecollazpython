"""Pruebas exactas del cambio de presupuesto en UN_PASO_MAS.md."""

import argparse
from fractions import Fraction

from cotejar_tres_unos import caminar, paso
from ventana_familias import ruta


def bloques(y, n):
    """Tras cada inversión, bajar una cifra ternaria y seguir en 2 módulo 3."""
    assert y % 3 == 2
    divisiones = []
    for _ in range(n-1):
        posibles = [q for q in (2, 4, 6) if (2**(q+1)*y-1) % 9 == 6]
        assert len(posibles) == 1
        q = posibles[0]
        divisiones.append(q)
        y = (2**(q+1)*y-1)//3
        assert y % 3 == 2
    return divisiones, y


def residuo(r, J):
    p, s = caminar(r, 5)
    g, d = s+1, J-4
    n = d+g
    modulo = 3**n
    y = ((p+1)*3**d*pow(2, -d, modulo)-1) % modulo
    y += modulo*(p+1)
    qs, x = bloques(y, n)
    assert bloques(y+modulo, n)[0] == qs
    assert (y+1) % 3**d == 0
    w = 2**d*((y+1)//3**d)-1
    k, resto = divmod(w-p, 3**g)
    assert resto == 0 and k >= 0
    a = r+96*k
    assert caminar(a, 5) == (w, s)
    assert caminar(a, J+1) == (y, s+d)

    b = len(qs)+sum(qs)
    assert caminar(x, b) == (y, n-1)
    # El ciclo ternario de entrada admite diversas alturas.
    for t in (0, 1, 7):
        v = x + 3*2**b*t
        assert caminar(v, b) == (y+modulo*t, n-1)
        for q in reversed(qs):
            assert v % 2 == 1
            v = paso(v)
            assert v % 2**q == 0
            v //= 2**q
        assert v == y+modulo*t

    B = Fraction(3**(s+J-5), 2**J)
    U = 2*Fraction(3, 2)**(J+1)
    G = Fraction(2**b, 3**(n-1))
    assert B > Fraction(3, 2)**4
    assert B*Fraction(3, 2) == Fraction(3**(s+d), 2**(J+1))
    assert G > 48*U/B
    assert G < Fraction(3, 2)**(10*(n-1))
    assert b <= 7*(n-1)
    return b, b+10*(n-1), tuple(qs.count(q) for q in (2, 4, 6))


def ejemplo(tope):
    n = 3046011
    h = n.bit_length()-1
    sitios = ruta(n, tope)
    primeras = []
    for a in range(27, n, 96):
        for z, j in ruta(a, tope).items():
            if z in sitios:
                primeras.append((sitios[z], j, a, z))
                break
    assert len(primeras) == (n-27)//96
    antes = min(o for o in primeras if o[1] <= 64)
    nuevos = [o for o in primeras if o[0] <= h]
    assert antes == (24, 45, 1335579, 96488)
    assert nuevos == [(18, 65, 2082075, 228710)]
    # Segunda prueba, sólo las salidas que pueden competir con los testigos.
    tramo = []
    z = n
    for _ in range(25):
        tramo.append(z)
        z = paso(z)
    menores = {}
    for a in range(n-96, 26, -96):
        z = a
        for j in range(66):
            if z in sitios:
                menores[z] = min(menores.get(z, (66, 0)), (j, a))
            if z % 2:
                z = 3*z+1
            z //= 2
    for J, esperado in [(64, antes), (65, nuevos[0])]:
        otra = min((i, *menores[z], z) for i, z in enumerate(tramo) if z in menores and menores[z][0] <= J)
        assert otra == esperado
        print("n", n, "menores", len(primeras), "h", h, "J", J, "(i,j,a,y)", otra)


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--menor", type=int, required=True)
    argumentos.add_argument("--tope", type=int, required=True)
    opciones = argumentos.parse_args()
    if not __debug__ or opciones.menor < 35 or opciones.tope < 1:
        raise ValueError("Se requieren aserciones, J≥35 y tope positivo")
    ejemplo(opciones.tope)
    for J in sorted({35, 64, 68, opciones.menor}):
        filas = [residuo(r, J) for r in range(1, 97)]
        print(f"J={J}, {len(filas)} filas correctas, máximo de pasos en bloques {max(f[0] for f in filas)}")
        print("Fila 27, pasos en bloques, cota con subida, cantidades de 2, 4, 6", filas[26])


if __name__ == "__main__":
    ejecutar()
