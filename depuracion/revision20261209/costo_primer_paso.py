"""Presupuesto impar mínimo para visitar T(m) desde abajo con v₃(m) fijada."""

import argparse

from cotejar_brecha import paso


def primera_llegada(z, presupuesto):
    y, impares, largo = z, 0, 0
    while y != 1 and impares <= presupuesto:
        impares += y % 2
        y = paso(y)
        largo += 1
    if y == 1 and impares <= presupuesto:
        return largo, impares
    return None


def largo_minimo(v):
    s = v + 1
    potencia = 3**s
    largo, raiz = 2*s, 1
    z = 2
    while z*potencia <= 2**largo:
        if z % 3 != 2:
            entrada = primera_llegada(z, s)
            if entrada is not None:
                tiempo, impares = entrada
                opcion = tiempo + 2*(s-impares)
                if opcion < largo:
                    largo, raiz = opcion, z
        z += 1
    return largo, raiz


def cotejo_inverso(v):
    # Árbol de palabras realmente legales, contado por longitud física.
    s = v + 1
    estados = {(1, 0)}
    for j in range(2*s + 1):
        if any(k == s and z % 3 != 2 for z, k in estados):
            return j
        nuevos = set()
        for z, k in estados:
            if k + 2*s-j-1 >= s:
                nuevos.add((2*z, k))
            if k < s and z % 3 == 2:
                nuevos.add(((2*z-1)//3, k+1))
        estados = nuevos
    raise AssertionError("El ciclo de uno garantiza una solución.")


def certificado(v):
    largo, z = largo_minimo(v)
    d = 1
    while 2**(largo+d) >= 3**(v+d):
        d += 1
    mod = 3**d
    u = -(z+1)*pow(2**largo, -1, mod) % mod
    if u % 2 == 0:
        u += mod
    m = 3**v * u
    a = 2**d * ((z+2**largo*u+1)//mod) - 1
    b = v+1+d
    for k in (0, 1, 5):
        um = u + 2*mod*k
        candidato = 3**v * um
        testigo = a + 2**(largo+d+1)*k
        assert candidato % 2 == 1 and um % 3 != 0 and 0 < testigo < candidato
        y, usados = testigo, 0
        for _ in range(d+largo+1):
            usados += y % 2
            y = paso(y)
        assert usados == b and y == paso(candidato)
    return b, largo, d, z, m, a


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--hasta", required=True, type=int)
    opciones.add_argument("--cotejo-inverso", required=True, type=int)
    args = opciones.parse_args()
    if not 1 <= args.cotejo_inverso <= args.hasta:
        opciones.error("Se requiere 1 ≤ cotejo inverso ≤ hasta.")
    for v in range(1, args.hasta+1):
        b, largo, d, z, m, a = certificado(v)
        if v <= args.cotejo_inverso:
            assert largo == cotejo_inverso(v)
        print(v, b, largo, d, z, m, a)
