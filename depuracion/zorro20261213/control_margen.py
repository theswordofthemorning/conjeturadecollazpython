"""Barreras afines antes de un retorno sin visita de cuatro pasos."""
from argparse import ArgumentParser
from collections import defaultdict, deque
from fractions import Fraction
from pathlib import Path

from control_reinicios import paso


TECHO = Fraction(256, 27), Fraction(462, 27)
MARCA = (0, 11, 20)
ESCALA = 3888
TRASLADO = 10*ESCALA


def limite(z, c):
    factor = 3**max(1-z, 0)
    return TECHO[0]/factor, (TECHO[1]-(min(c, 26) if z <= 0 else 0))/factor


def piso(clave):
    if clave == MARCA:
        return Fraction(27, 16), Fraction(23, 16)
    return Fraction(1), Fraction(0)


def mover(clave, a):
    z, c, t = clave
    b = (c+a) % 2
    j = z+a-b
    peso = b+max(j-1, 0)-max(z-1, 0)
    doble = 3**peso*c + 3**max(j-1, 0)*b - 3**max(1-j, 0)*a
    assert doble % 2 == 0
    return j, doble//2, (14*(3**a*t+a)) % 27


def flechas():
    for z in range(-1, 4):
        for c in range(1, 55):
            for t in range(27):
                for a in (0, 1):
                    if z == -1 and (not a or c < 5 or c % 2 == 0):
                        continue
                    clave = z, c, t
                    hijo = mover(clave, a)
                    if hijo[1] > 0:
                        yield clave, a, hijo


def umbrales():
    padres = defaultdict(list)
    for clave, a, hijo in flechas():
        padres[hijo].append((clave, a))
    tabla = {(1, 1, t): piso((1, 1, t)) for t in range(27)}
    cola = deque(tabla)
    while cola:
        hijo = cola.popleft()
        u, v = tabla[hijo]
        for clave, a in padres[hijo]:
            valor = max(piso(clave), (2*u/3**a, (2*v-a)/3**a))
            if valor < tabla.get(clave, limite(*clave[:2])):
                tabla[clave] = valor
                cola.append(clave)
    return tabla


def verificar(tabla):
    # El orden lexicográfico sólo propone las filas. Se comprueban la
    # pendiente y el valor en 500 para validar cada flecha en todo N≥500.
    def domina(mayor, menor):
        u, v = mayor
        x, y = menor
        return x <= u and 500*x+y <= 500*u+v

    assert tabla[MARCA] == piso(MARCA)
    for t in range(27):
        assert tabla[1, 1, t] == (1, 0) and tabla[2, 1, t] == (2, 0)
    for (z, c, t), valor in tabla.items():
        assert z <= 3 and 0 < c <= 25
        if z == 3 and c >= 5:
            assert domina(valor, (5, 0))
    for clave, a, hijo in flechas():
        if hijo not in tabla:
            continue
        w = tabla.get(clave, limite(*clave[:2]))
        u, v = tabla[hijo]
        assert domina(piso(clave), w) or domina((2*u/3**a, (2*v-a)/3**a), w)
    print("Pares, ternas y rectas distintas", len({k[:2] for k in tabla}),
          len(tabla), len(set(tabla.values())))
    print("Umbral de la marca", *tabla[MARCA])
    print("Umbral inicial", *tabla[2, 1, 2])
    final = 0
    for n in range(2, 600):
        x, y = n, n+1
        for i in range(1, 23):
            x, y = paso(x), paso(y)
            if x < n or 27*max(x, y) >= 256*n+462:
                final = max(final, i)
                break
            assert y != x+1
        else:
            raise AssertionError(n)
    print("Última salida del marco entre 2 y 599", final)


def recta(valor):
    u, v = valor
    a, b = ESCALA*u, TRASLADO+ESCALA*v
    assert a.denominator == b.denominator == 1 and b >= 0
    return f"({a}, {b})"


def expresion(fila):
    # Reducir las condiciones cuando sólo importan una o dos cifras.
    for m in (1, 3, 9, 27):
        if all(v == fila[t % m] for t, v in enumerate(fila)):
            break
    comun = max(sorted(set(fila)), key=fila.count)
    casos = [f"if t%{m} == {i} then {recta(v)} else "
             for i, v in enumerate(fila[:m]) if v != comun]
    return "".join(casos)+recta(comun)


def fuente(tabla):
    filas = ["/- Generado por control_margen.py. El índice de Lean es 1+z. -/",
             "namespace Franjas.Margen", "abbrev Linea := Nat × Nat",
             "def tope (z c : Nat) : Linea :=",
             "  if z=0 then (4096, 46272-432*min c 26) else",
             "  if z=1 then (12288, 61056-1296*min c 26) else (36864,105408)",
             "def umbral (z c t : Nat) : Linea :=", "  match z, c with"]
    for z, c in sorted({k[:2] for k in tabla}):
        fila = [tabla.get((z, c, t), limite(z, c)) for t in range(27)]
        filas.append(f"  | {z+1}, {c} => {expresion(fila)}")
    return "\n".join(filas+["  | _, _ => tope z c", "end Franjas.Margen", ""])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--salida", type=Path, required=True)
    args = parser.parse_args()
    tabla = umbrales()
    verificar(tabla)
    args.salida.write_text(fuente(tabla), encoding="utf-8")
