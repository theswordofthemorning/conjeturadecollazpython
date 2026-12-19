"""Lector independiente de costes por fase, con balance racional exacto."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
from math import lcm


def mapa(x):
    return (3*x+1)//2 if x % 2 else x//2


def fases():
    lista = []
    for raiz in (-1, -5, -17):
        j = raiz
        while j not in lista:
            lista.append(j)
            j = mapa(j)
        assert j == raiz
    assert len(lista) == 15
    return tuple(lista)


def sistema():
    universo = fases()
    estados = [()]
    tabla = []
    for s in estados:
        fila = []
        for b in (0, 1):
            cobra = not any(x % 2 == b for x in s)
            nuevo = tuple(sorted(mapa(x) for x in (universo if cobra else s) if x % 2 == b))
            assert nuevo
            if nuevo not in estados:
                estados.append(nuevo)
            fila.append((int(cobra), estados.index(nuevo)))
        tabla.append(tuple(fila))
    return estados, tabla


def gauss(a):
    n = len(a)
    for i in range(n):
        j = next(j for j in range(i, n) if a[j][i])
        a[i], a[j] = a[j], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for j in range(n):
            if i != j:
                a[j] = [x-a[j][i]*y for x, y in zip(a[j], a[i])]
    assert all(x == int(i == j) for i, fila in enumerate(a)
               for j, x in enumerate(fila[:-1]))
    return [fila[-1] for fila in a]


def potenciales(tabla):
    n = len(tabla)
    a = []
    for i, ((r, t), (s, u)) in enumerate(tabla):
        fila = [2] + [2*(i == j)-(t == j)-(u == j) for j in range(1, n)]
        a.append(list(map(Fraction, fila+[r+s+(t == 0)+(u == 0)-2*(i == 0)])))
    tasa, *resto = gauss(a)
    valores = [Fraction(1)]+resto
    base = lcm(*(v.denominator for v in valores+[tasa]))
    entradas = [int(v*base) for v in valores]
    p = int(tasa*base)
    cota = 0
    for i, fila in enumerate(tabla):
        z = [base*r+entradas[j]-entradas[i]-p for r,j in fila]
        assert sum(z) == 0
        cota = max(cota, max(z))
    assert min(entradas) > 0 and max(entradas) == base and cota <= base
    return p, base, entradas, cota


def contrastar_estados(estados, tabla, archivo):
    import re
    patron = r"(?m)^  \| (\d+) => ⟨\[([\d, ]*)\], (\d+), (\d+),"
    filas = re.findall(patron, archivo.read_text())
    assert len(filas) == len(estados)
    for i, lista, par, impar in filas:
        n = int(i)
        assert set(map(int, lista.split(", "))) == {-g for g in estados[n]} if lista else not estados[n]
        for b, j in enumerate((int(par), int(impar))):
            assert tabla[n][b] == (int(j <= 2), j)


def emitir(archivo, p, q, valores, cota):
    with archivo.open("w") as f:
        print("""import CriterioCamaleonas

/- Generada con control/balance_fases.py. El núcleo comprueba
   los 58 pasos sobre el autómata de la fase 2. -/
namespace Baile
open Camaleonas""", file=f)
        print(f"def tarifa : Nat := {p}\ndef base : Nat := {q}\ndef tope : Nat := {cota}", file=f)
        print("def valor (s : Estado) : Nat :=\n  match s.val with", file=f)
        for i, v in enumerate(valores):
            print(f"  | {i} => {v}", file=f)
        print("""  | _ => 0

def pago (s : Estado) (b : Bool) := base*cobra s b+valor (avanza s b)

theorem balance : ∀ s : Estado,
    0<valor s ∧ valor s≤base ∧
    pago s false + pago s true = 2*(valor s+tarifa) ∧
    ∀ b : Bool, pago s b ≤ valor s+tarifa+tope ∧ valor s+tarifa ≤ pago s b+tope := by
  decide +kernel

#print axioms balance
end Baile""", file=f)


if __name__ == "__main__":
    argumentos = ArgumentParser()
    argumentos.add_argument("--salida", type=Path, required=True)
    opciones = argumentos.parse_args()
    estados, tabla = sistema()
    carpeta = Path(__file__).resolve().parents[3]/"raton20261212"
    contrastar_estados(estados, tabla, carpeta/"AutomataCamaleonas.lean")
    p, q, valores, cota = potenciales(tabla)
    emitir(opciones.salida, p, q, valores, cota)
    print("Estados", len(estados), "transiciones", 2*len(estados))
    print("Tasa", Fraction(p,q), "desviación en un paso", Fraction(cota,q))
    print("Potenciales con denominador", q)
    print(*valores)
