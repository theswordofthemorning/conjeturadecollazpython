"""Clases ternarias que ya reciben un menor en i=18. Véase MARGEN_VARIABLE.md."""

import argparse
from collections import Counter
from fractions import Fraction
from pathlib import Path

from cotejar_tres_unos import caminar


def origen(u):
    return 786427+8**6*u


def buscar(tope):
    """Retroceso desde T^18(x). El parámetro u conserva sus trits aún libres."""
    abiertos = [(1594318, 0, 0)]
    hallados = {}
    for j in range(1, tope+1):
        siguientes = []
        for y, s, u in abiertos:
            for bit in (0, 1):
                z, resto = y, u
                if bit:
                    if s < 12 and y % 3 != 2:
                        continue
                    if s >= 12:
                        trit = ((2-y)*pow(2, 1-j, 3)) % 3
                        resto += 3**(s-12)*trit
                        z += 2**(j-1)*trit
                m = (2*z-bit)//3**bit
                peso = s+bit
                if peso > 12 and 2**j <= 8**6*3**(peso-12) and 0 < m < origen(resto):
                    hallados.setdefault((peso-12, resto), (m, j))
                elif 2**tope*9**6 < 8**6*3**(peso+tope-j):
                    siguientes.append((m, peso, resto))
        abiertos = siguientes
    minimos = {}
    for d, u in sorted(hallados):
        if not any((h, u % 3**h) in minimos for h in range(1, d)):
            minimos[d, u] = hallados[d, u]
    return minimos


def cotejar(reglas, tope):
    ocupados = set()
    largo = max(d for d, _ in reglas)
    for (d, u), (m, j) in reglas.items():
        assert 0 <= u < 3**d and j <= tope
        for k in (0, 1, 2, 2**127+1):
            x, w = origen(u+3**d*k), m+2**j*k
            assert 0 < w < x
            y, s = caminar(w, j)
            assert s == 12+d and caminar(x, 18) == (y, 12)
        assert 2**j <= 8**6*3**d
        for resto in range(u, 3**largo, 3**d):
            assert resto not in ocupados
            ocupados.add(resto)
    masa = sum(Fraction(1, 3**d) for d, u in reglas)
    assert len(ocupados) == masa * 3**largo
    print(f"i=18, j≤{tope}, hojas={len(reglas)}, masa={masa}")
    print("Hojas por profundidad", sorted(Counter(d for d, u in reglas).items()))
    print("Reglas (d,u) -> (m,j) de profundidad ≤4",
          {r: w for r, w in reglas.items() if r[0] <= 4})
    return masa


def arbol(reglas):
    prefijos = {(h, u % 3**h) for d, u in reglas for h in range(d)}

    def rama(d, u):
        if (d, u) in reglas:
            m, j = reglas[d, u]
            return f"(.hoja {m} {j})"
        if (d, u) not in prefijos:
            return ".hueco"
        hijos = [rama(d+1, u+i*3**d) for i in range(3)]
        sep = " " if sum(map(len, hijos)) < 70 else "\n"+"  "*(d+2)
        return "(.nodo"+sep+sep.join(hijos)+")"

    return rama(0, 0)


def generar(reglas):
    return f"""/- Generado por precoces_doce.py. -/
import MargenVariable

namespace MargenVariable
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def certificado : Ternario :=
  {arbol(reglas)}

theorem valido : compruebaT certificado 0 0 = true := by decide +kernel
theorem recuento : hojas certificado = 716 ∧ masa certificado 11 = 88936 := by decide +kernel

theorem precoces (u : Nat) (h : admite certificado u = true) : Temprano u := by
  simpa using visita certificado 0 0 u valido h

end MargenVariable
#print axioms MargenVariable.precoces
#print axioms MargenVariable.recuento
"""


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--tope", required=True, type=int, choices=range(20, 46))
    argumentos.add_argument("--lean", type=Path)
    opciones = argumentos.parse_args()
    if not __debug__:
        raise ValueError("Se requieren las aserciones de Python")
    reglas = buscar(opciones.tope)
    masa = cotejar(reglas, opciones.tope)
    if opciones.lean:
        if opciones.tope != 35:
            raise ValueError("El certificado usa j≤35")
        assert len(reglas) == 716 and masa == Fraction(88936, 177147)
        opciones.lean.write_text(generar(reglas), encoding="utf-8")


if __name__ == "__main__":
    ejecutar()
