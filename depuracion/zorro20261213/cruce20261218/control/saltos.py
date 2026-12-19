"""Comprueba aristas enteras y genera dos certificados para el núcleo de Lean."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path


def leer(tabla, grafo):
    with tabla.open() as f:
        tasas = {int(h["D"]): (int(h["s"]), int(h["t"])) for h in DictReader(f)}
    assert set(tasas) == set(range(183, 501))
    assert all(0 < s and 0 < t and s+t <= 550 for s, t in tasas.values())
    filas = []
    anchos = set()
    referencias = set()
    cortas = 0
    for linea in grafo.read_text().splitlines():
        i, k, c, x, b, j, l, d = map(int, linea.split())
        assert i == len(filas)
        r = 2402+13*k
        if i == 0:
            assert (k, c, x, b, j, l, d) == (0, 313028, 26083328, 0, -1, -1, 0)
            filas.append((r, c, x, 0, 0, 0, 0))
            continue
        assert 0 <= j < i and -1 <= l < i and 2 <= b <= 100
        r0, c0, x0 = filas[j][:3]
        referencias.add(j)
        nivel = r0+13*b
        assert 2400+13*k+2402 <= 12000
        assert 317*(2399+nivel) <= 200*((b-1)*d+238)
        s, t = tasas[d]
        anchos.add(d)
        a, u = (d-91)*t, d*(s+t)
        if l < 0:
            cortas += 1
            assert nivel == r and c == c0+63+b*d
            assert x == (u*(50*x0-65536)-a*50*155*65536)//(50*(u-a))
        else:
            referencias.add(l)
            r1, c1, z = filas[l][:3]
            assert nivel == r1 and r1+13 == r
            assert c == max(c0+63+b*d+123, c1+278)
            assert x == (143*u*(50*x0-65536)+50*1790*a*z)//(50*(143*u+1647*a))
        filas.append((r, c, x, d, j, l+1, b-1))
    assert referencias == set(range(len(filas)-1))
    print(len(filas), "vértices,", cortas, "finales,", len(filas)-cortas-1,
          "bifurcaciones,", len(anchos), "polígonos usados,", filas[-1][:3])
    return filas, {d: tasas[d] for d in anchos}


def empaquetar(fila, bits):
    assert len(fila) == len(bits)
    valor = 0
    for v, k in reversed(list(zip(fila, bits))):
        assert 0 <= v < 1 << k
        valor = (valor << k) + v
    return valor


def tramos(nombre, inicio, total, paso):
    def une(desde, hasta):
        if hasta-desde == 1:
            return f"prueba{desde}"
        medio = (desde+hasta)//2
        return f"(enlaza {une(desde, medio)} {une(medio, hasta)})"

    sub = []
    for i, a in enumerate(range(inicio, inicio+total, paso)):
        n = min(paso, inicio+total-a)
        sub.append(f"private theorem prueba{i} : Tramo ({nombre}) {a} {n} :=\n"
                   "  comprueba (by decide +kernel)\n")
    return "".join(sub), une(0, len(sub))


AJUSTES = """
-- Generado por control/saltos.py. Cada comprobación pasa por el núcleo.
namespace Ratón.Flexible
open CollatzLocal.Narrow
set_option exponentiation.threshold 1000000
set_option maxHeartbeats 40000000
set_option maxRecDepth 50000
"""


def poligonos(tasas, destino):
    datos = sum(empaquetar(v, (10, 10)) << (20*d) for d, v in tasas.items())
    pruebas, arbol = tramos("poligono dic", 183, 318, 4)
    with (destino/"Poligonos.lean").open("w") as f:
        print("import Diccionario", AJUSTES, sep="\n", file=f)
        print(f"def dic : ℕ := {hex(datos)}", pruebas, sep="\n", file=f)
        print(f"theorem ganancias : Cubos dic := cubos {arbol}", file=f)
        print("#print axioms ganancias\nend Ratón.Flexible", file=f)


def saltos(filas, destino):
    bits = (14, 19, 28, 9, 16, 16, 7)
    n = len(filas)
    grupo = 256
    hojas = []
    for i in range(0, n, grupo):
        hojas.append(sum(empaquetar(fila, bits) << (112*j)
                         for j, fila in enumerate(filas[i:i+grupo])))

    def rango(a, b):
        if b-a == 1:
            return f"hoja{a}"
        m = (a+b)//2
        return f"(if i < {m*grupo} then {rango(a, m)} else {rango(m, b)})"

    pruebas, arbol = tramos("valida dic tabla", 0, n, 128)
    r, c, x = filas[-1][:3]
    with (destino/"Saltos.lean").open("w") as f:
        print("import VerificaSaltos\nimport Poligonos", AJUSTES, sep="\n", file=f)
        for i, dato in enumerate(hojas):
            print(f"private def hoja{i} : ℕ := {hex(dato)}", file=f)
        print(f"private def tabla (i : ℕ) := parte {rango(0, len(hojas))} (112*(i%{grupo})) 112",
              pruebas, sep="\n", file=f)
        print(f"private theorem completo : Tramo (valida dic tabla) 0 {n} := {arbol}", file=f)
        print(f"""
theorem salida {{F : Finset ℕ}} (h : Deficit F 2400 2402 313028 26083328) :
    Deficit F 2400 {r} {c} {x} := by
  have q := cadena h ganancias completo {n-1} (by decide)
  rw [show extra (tabla {n-1}) = {r} by decide +kernel,
      show tiempo (tabla {n-1}) = {c} by decide +kernel,
      show credito (tabla {n-1}) = {x} by decide +kernel] at q
  exact q

#print axioms salida
end Ratón.Flexible""", file=f)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--tabla", required=True, type=Path)
    p.add_argument("--grafo", required=True, type=Path)
    p.add_argument("--destino", required=True, type=Path)
    a = p.parse_args()
    a.destino.mkdir(parents=True, exist_ok=True)
    filas, tasas = leer(a.tabla, a.grafo)
    poligonos(tasas, a.destino)
    saltos(filas, a.destino)
