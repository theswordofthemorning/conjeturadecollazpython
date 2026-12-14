"""Comprueba un certificado afín de descenso de los cocientes y genera su prueba Lean."""
import argparse
from pathlib import Path


def paso(n):
    return n//2 if n % 2 == 0 else (3*n+1)//2


def separar(n):
    i = 0
    while n % 3 == 0:
        i += 1
        n //= 3
    return i, n


def seguir(a, b, palabra, c):
    # Cada terna representa z ↦ (i z+j)/k. Leer las aristas en ambos sentidos.
    reglas = ((2, 0, 1), (3, 0, 1), (1, 0, 2), (1, 0, 3),
              (3, 1, 2), (2, -1, 3), (c, 1, 1), (1, -1, c),
              (3, 1, 1), (1, -1, 3))
    camino = [(a, b)]
    for letra in palabra:
        i, j, k = reglas[int(letra)]
        x, rx = divmod(a*i, k)
        y, ry = divmod(b*i+j, k)
        assert rx == ry == 0 and min(x, y) > 0
        if letra in "4589":
            u, w = (a, b) if letra in "48" else (x, y)
            assert u % 6 == 0 and w % 2 == 1 and w % 3 != 0
        if letra in "67":
            u, w = (a, b) if letra == "6" else (x, y)
            assert u % 6 == 0 and w % 2 == 1 and w % 3 != 0
        camino.append((x, y))
        a, b = x, y
    return camino


def contrastar(x, y, letra, exponente):
    # Directamente sobre los enteros, con T y el cociente coprimo con 3.
    if letra in "23579":
        x, y = y, x
    i, u = separar(x)
    j, w = separar(y)
    if letra in "13":
        assert u == w and j == i+1
    elif letra in "02":
        assert i == j and w == 2*u and paso(w) == u
    elif letra in "45":
        assert i == j == 0 and paso(u) == w
    elif letra in "89":
        assert i == j == 0 and paso(u) == paso(w)
    else:
        # Se verifica la instancia de la hipótesis. La reunión queda condicionada.
        assert i == j == 0 and x % 2 == 1 and w == 3**exponente*u+1
        assert paso(3**(exponente-1)*x) == paso(w)


def verificar(archivo, exponente, inicio, parametros):
    tabla = {}
    usos = 0
    aristas = 0
    for fila in archivo.read_text(encoding="utf-8").splitlines():
        a, b, palabra = fila.split()
        a, b = int(a), int(b)
        assert (a, b) not in tabla and 1 <= b <= a
        assert a % inicio == 0 and (a//inicio).bit_count() == 1
        camino = seguir(a, b, palabra, 3**exponente)
        d, e = camino[-1]
        assert d <= a and (e < b or e == b == 1 and d < a)
        for v in parametros:
            valores = [x*v+y for x, y in camino]
            assert valores[-1] < valores[0] or valores[-1] == valores[0] == 1
            for x, y, letra in zip(valores, valores[1:], palabra):
                contrastar(x, y, letra, exponente)
        tabla[a, b] = camino
        aristas += len(palabra)
        usos += palabra.count("6")+palabra.count("7")
    periodo = max(a for a, _ in tabla)
    cubiertos = bytearray(periodo)
    for a, b in tabla:
        assert periodo % a == 0
        for n in range(b-1, periodo, a):
            assert cubiertos[n] == 0
            cubiertos[n] = 1
    assert all(cubiertos)
    print("exponente", exponente, "inicio", inicio)
    print("clases", len(tabla), "periodo", periodo, "aristas", aristas,
          "máximo", max(len(p)-1 for p in tabla.values()), "usos de la hipótesis", usos)
    print("contraste directo en v =", *parametros)
    return tabla


def arbol(tabla, a, b):
    if (a, b) in tabla:
        return f"via_{a}_{b}"
    izq = arbol(tabla, 2*a, b)
    der = arbol(tabla, 2*a, b+a)
    return f"(dos (a:={a}) (b:={b}) {izq} {der})"


def generar(tabla, exponente, inicio, llegada=False):
    modulo = "LlegadaNucleo" if llegada else "DescensoPositivo"
    espacio = "LlegadaNucleo" if llegada else "NucleoPositivo"
    lineas = [f"import {modulo}", "", f"namespace {espacio}.Tabla",
              "set_option maxRecDepth 16384", "set_option maxHeartbeats 8000000",
              f"def datos : Nat := 3^{exponente}", ""]
    for (a, b), p in tabla.items():
        lineas.extend([f"theorem via_{a}_{b} : Familia datos {a} {b} :=",
                       f"  cert {p[-1]} {p[1:-1]} (by decide +kernel) (by decide)", ""])
    lineas.extend(["theorem descenso : Desciende (Regla datos) := by",
                   f"  apply cubrir (D:={inicio}) (by decide)", "  intro b hb hu"])
    for b in range(1, inicio+1):
        lineas.extend([f"  by_cases h{b} : b={b}", f"  · rw [h{b}]",
                       "    exact "+arbol(tabla, inicio, b)])
    lineas.extend(["  omega", "", "#print axioms descenso", f"end {espacio}.Tabla", ""])
    return "\n".join(lineas)


def main():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument("certificado", type=Path)
    for nombre in ("exponente", "inicio"):
        lector.add_argument("--"+nombre, type=int, required=True)
    lector.add_argument("--parametros", type=int, nargs="+", required=True)
    lector.add_argument("--lean", type=Path, required=True)
    lector.add_argument("--llegada", type=Path, help="Prueba adicional con la equivalencia de llegada a 1")
    p = lector.parse_args()
    if (not __debug__ or min(p.inicio, p.exponente) < 1
            or min(p.parametros) < 0 or not {0, 1} <= set(p.parametros)):
        lector.error("Revisar parámetros y ejecutar con aserciones activadas")
    datos = p.exponente, p.inicio
    tabla = verificar(p.certificado, *datos, p.parametros)
    p.lean.write_text(generar(tabla, *datos), encoding="utf-8")
    if p.llegada:
        p.llegada.write_text(generar(tabla, *datos, llegada=True), encoding="utf-8")


if __name__ == "__main__":
    main()
