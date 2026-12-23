"""R149 · Codex B. Umbral de peso para TODAS las clases de un módulo.

python3 -IB CodexBQEstados.py                 # informe y comprobación
python3 -IB CodexBQEstados.py 589824 96141312
python3 -IB CodexBQEstados.py --factores 16 2 163

Coste de la tabla gobernado por q, parte coprima con 6. Una consulta con
q grande puede requerir mucho tiempo. --factores evita construir 2^d*3^h.
"""
import argparse
from functools import lru_cache
from math import gcd


def separa(n, p):
    if n <= 0:
        raise ValueError("el entero debe ser positivo")
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v, n


def parte(m):
    d, n = separa(m, 2)
    h, q = separa(n, 3)
    return d, h, q


def phi(n):
    """Totiente de q impar por división de prueba."""
    a, j = n, 3
    while j*j <= n:
        if n % j == 0:
            a = a//j*(j-1)
            _, n = separa(n, j)
        j += 2
    return a if n == 1 else a//n*(n-1)


def potencias(m):
    """El ciclo exacto sustituye a la cota φ(m) de la prueba."""
    a = 1
    while True:
        yield a
        a = 2*a % m
        if a == 1:
            return


@lru_cache(maxsize=128)
def tabla(q, k):
    """Cardinales de R_r para k fijo, hasta la primera cobertura."""
    return tuple(map(len, conjuntos(q, k)))


def conjuntos(q, k):
    if k < 0 or q <= 0 or gcd(q, 6) != 1:
        raise ValueError("k debe ser no negativo y q positivo coprimo con 6")
    a = 3**(k+1)
    opciones = {}
    for z in potencias(a*q):
        opciones.setdefault(z % a, set()).add(z % q)
    actual = frozenset(opciones[1])
    yield actual
    if len(actual) == q:
        return
    # Cada j entre 0 y 2*3^k-1 y cada i compatible. Sólo se agrupan
    # transformaciones que son iguales como funciones módulo q.
    pasos = set()
    coef = 3
    for _ in range(2*3**k):
        pasos.update((coef % q, b) for b in opciones[(1-coef) % a])
        coef = 2*coef % (a*q)
    while len(actual) < q:
        nuevos = set()
        for x, b in pasos:
            nuevos.update((x*t+b) % q for t in actual)
            if len(nuevos) == q:
                break
        if len(nuevos) <= len(actual):
            raise ArithmeticError("falló el crecimiento estricto")
        actual = frozenset(nuevos)
        yield actual


def umbral(d, h, q):
    """Devuelve K mínimo y los cardinales probados con k variable."""
    if min(d, h) < 0 or q <= 0 or gcd(q, 6) != 1:
        raise ValueError("d, h ≥ 0 y q > 0 coprimo con 6")
    v, _ = separa(phi(q), 3)
    traza = []
    for r in range(1, q+1):
        k = min(d+h+r-1, v)
        c = tabla(q, k)
        cantidad = c[min(r, len(c))-1]
        traza.append(cantidad)
        if cantidad == q:
            return d+r, tuple(traza)
    raise ArithmeticError("se superó la cota d+q")


def completa(q, k):
    """Control independiente sin normalizar, en el anillo completo."""
    a = 3**(k+1)
    c = a*q
    # Ciclo obtenido recorriendo todas las potencias hasta el exponente
    # c, con repeticiones. φ(c) < c porque c es múltiplo de 3.
    dos = {pow(2, i, c) for i in range(c)}
    todos = {0}
    for _ in range(q):
        todos = {(3*y+x) % c for x in dos for y in todos}
        seccion = frozenset(y % q for y in todos if y % a == 1)
        if len(todos) != len(seccion)*2*3**k:
            raise ArithmeticError("difieren los cardinales de las secciones")
        yield seccion
        if len(seccion) == q:
            return
    raise ArithmeticError("control incompleto")


def control():
    pares, capas = 0, 0
    for q in range(1, 54, 2):
        if q % 3 == 0:
            continue
        if phi(q) != sum(gcd(n, q) == 1 for n in range(q)):
            raise ArithmeticError(f"totiente de {q}")
        v, _ = separa(phi(q), 3)
        for k in range(4):
            a = list(completa(q, k))
            b = list(conjuntos(q, min(v, k)))
            if a != b:
                raise ArithmeticError(f"q={q}, k={k}")
            pares += 1
            capas += len(a)
    return pares, capas


def fila(d, h, q):
    minimo, capas = umbral(d, h, q)
    print(d, h, q, separa(phi(q), 3)[0], minimo, ",".join(map(str, capas)))


def informe():
    n, r = control()
    print("Contraste de conjuntos exactos contra el módulo sin recortar")
    print("1 ≤ q ≤ 53, (q,6)=1, k=0..3,", n, "pares y", r, "capas")
    print("d h q v3(phi(q)) K_min cardinales_por_peso")
    for q in (1, 5, 7, 11, 13, 17, 19, 25, 35, 73, 163):
        fila(16, 2, q)
    for h in range(5):
        fila(0, h, 163)
    fila(10**9, 10**9, 163)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("modulos", type=int, nargs="*")
    p.add_argument("--factores", nargs=3, type=int, metavar=("d", "h", "q"))
    args = p.parse_args()
    try:
        if not args.modulos and not args.factores:
            informe()
            return
        print("d h q v3(phi(q)) K_min cardinales_por_peso")
        if args.factores:
            fila(*args.factores)
        for m in args.modulos:
            fila(*parte(m))
    except ValueError as error:
        p.error(str(error))


if __name__ == "__main__":
    main()
