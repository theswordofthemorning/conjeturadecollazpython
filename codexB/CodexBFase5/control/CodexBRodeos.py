"""R83. Dos salidas certificadas para cada una de las 95 clases.

Se trabaja con la posición de un resto entre las potencias de dos
módulo 3^h. Ningún entero grande de la órbita necesita construirse.
"""
import argparse
from collections import Counter
from pathlib import Path
import re

RAIZ = Path(__file__).resolve().parents[1]
ARCHIVO = RAIZ / "cruces/CodexBTablaDeRodeos.lean"
FUENTE = RAIZ / "cruces/CodexBClasesCriticas.lean"
CLASES = [tuple(map(int, t)) for t in
          re.findall(r"\((\d+),(\d+)\)", FUENTE.read_text().split("def clases :=")[0])]
assert len(CLASES) == len(set(CLASES)) == 95
assert all(r % 9 == 7 and 21 <= h <= 29 and r < 3**h for r, h in CLASES)


def vuelta(h):
    return 2*3**(h-1)


def posicion(r, h):
    """El siguiente trito deja tres opciones. Sólo una acierta."""
    assert 0 < h and r % 3
    a = int(r % 3 == 2)
    for k in range(1, h):
        q = 3**(k+1)
        a, = (t for t in range(a, vuelta(k+1), vuelta(k)) if pow(2, t, q) == r % q)
    assert 0 <= a < vuelta(h) and pow(2, a, 3**h) == r % (3**h)
    return a


L = [posicion(r, h) for r, h in CLASES]
ANCHO = vuelta(18)


def elige(r, h, k):
    """En la subida inversa, saltar k duplicaciones antes del corte."""
    t = r*pow(2, -k, 3**h) % (3**h)
    if t % 3 != 1 or t % 9 == 1:
        return None
    u = (t-1)//3
    c = posicion(u, h-1)
    assert pow(2, k, 3**h)*(3*u+1) % (3**h) == r
    d, j = min(((a-c) % vuelta(min(h-1, l)), j)
               for j, (a, (_, l)) in enumerate(zip(L, CLASES)))
    # El primer choque posible se alcanza en la proyección común.
    s, l = CLASES[j]
    m = 3**min(h-1, l)
    assert pow(2, d, m)*u % m == s % m
    return c, d


def tabla():
    filas, primeros, segundos = [], [], []
    for i, (r, h) in enumerate(CLASES):
        b, d = elige(r, h, 0)
        primeros.append(d)
        for k in range(267):
            q = elige(r, h, k)
            if q and q[1] > ANCHO:
                c, e = q
                segundos.append(e)
                filas.append((r, h, L[i], b, k, c))
                break
        else:
            raise AssertionError((r, h))
    assert min(primeros) > max(f[4] for f in filas)
    return filas, primeros, segundos


def lean(filas):
    cuerpo = ",\n   ".join("⟨" + ",".join(map(str, f)) + "⟩" for f in filas)
    return f"""import CodexBVerificaRodeo

/- Codex B · Generado por control/CodexBRodeos.py --lean.
   Columnas r, h, posición del corte, posición del primer desvío,
   antelación para el segundo y posición del segundo desvío. -/
namespace CodexBTablaDeRodeos
open CodexBVerificaRodeo
set_option maxRecDepth 30000
set_option maxHeartbeats 300000000
set_option Elab.async false

def tabla : List Fila :=
  [{cuerpo}]

theorem correcta : datos tabla := by
  unfold datos
  constructor <;> decide +kernel

end CodexBTablaDeRodeos
#print axioms CodexBTablaDeRodeos.correcta"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", action="store_true")
    args = p.parse_args()
    filas, u, v = tabla()
    if args.lean:
        print(lean(filas))
        return
    assert ARCHIVO.read_text().strip() == lean(filas)
    print("Clases", len(filas))
    print("Comparaciones de las dos salidas con todas las clases", 2*len(filas)**2)
    print("Mínima distancia al próximo corte posible con el desvío inmediato", min(u))
    print("Antelaciones elegidas y número de clases", sorted(Counter(f[4] for f in filas).items()))
    print("Mínima distancia al próximo corte posible con el segundo desvío", min(v))
    print("Longitud de una vuelta a 18 tritos", ANCHO)
    i = max(range(len(filas)), key=lambda i: filas[i][4])
    print("Mayor antelación, fila de prueba", filas[i])


if __name__ == "__main__":
    main()
