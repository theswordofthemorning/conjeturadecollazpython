"""R80. Dos certificados enteros para las preimágenes en la red 16 a 44.
Es suficiente comprobar las desigualdades locales al final. Se construyen
por iteración monótona con techo. No usa aritmética de coma flotante.
"""
import argparse
from pathlib import Path
import runpy

F = runpy.run_path(str(Path(__file__).with_name("CodexBClasesCriticas.py")))
BASE = F["BASE"]
M, J, K = 3**9, 3**8, 3**6
BLOQUEADOS = {r % M for r, h in F["leidas"]()}
PASOS = [(r, 2*r % M, (2*r-1)//3 % J if r % 9 in (2, 8) else 0)
         for r in range(M) if r % 3]
assert len(BLOQUEADOS) == 17 and all(h >= 9 for r, h in F["leidas"]())


def libres(v):
    g = v.copy()
    for i in range(0, M, 3):
        g[i] = 0
    for i in BLOQUEADOS:
        g[i] = 0
    return g


def potencia(a, b, c, techo):
    v = [techo]*M
    for t in range(2000):
        g, u = libres(v), v.copy()
        for r, e, o in PASOS:
            j = (a*g[e]+b*min(g[o], g[o+J], g[o+2*J]))//c
            u[r] = min(j, v[r])
        if u == v:
            return v, t
        v = u
    raise AssertionError("La iteración no llegó a un punto fijo")


def contrasta(v, a, b, c, bajo, alto):
    assert bajo <= min(v) <= max(v) <= alto

    def lee(x):
        return v[x % M] if x % 3 and x % M not in BLOQUEADOS else 0

    for z in range(3*M):
        if z % 3:
            izq = a*lee(2*z)
            der = b*lee((2*z-1)//3) if z % 3 == 2 else 0
            assert izq+der >= c*v[z % M]


def lean(u, v):
    mask = sum(1 << i for i in BLOQUEADOS)
    arr = [(x << 16) | y for x, y in zip(u, v)]
    assert max(arr) < 2**26
    cab = f"""import CodexBCortesCriticos

/- Codex B · Generado por control/CodexBExpansion.py --lean.
   Por cada resto hay dos pesos. Los 16 bits bajos son para
   la cuenta por altura y los 10 altos para la cuenta por pasos. -/
namespace CodexBTablaDeExpansion

def mascara : ℕ := {mask:#x}

def bloque : ℕ → ℕ
"""
    for i in range(27):
        x = sum(w << (26*k) for k, w in enumerate(arr[K*i:K*(i+1)]))
        cab += f"  | {i} => {x:#x}\n"
    return cab + """  | _ => 0

def bruto (r : ℕ) := (bloque (r/729) >>> (26*(r%729)))%67108864
def pasos (r : ℕ) := bruto r / 65536
def altura (r : ℕ) := bruto r % 65536
def permite (r : ℕ) := r%3 != 0 && !mascara.testBit r
def habil (f : ℕ → ℕ) (r : ℕ) := if permite r then f r else 0
def peor (f : ℕ → ℕ) (r : ℕ) :=
  min (habil f r) (min (habil f (r+6561)) (habil f (r+13122)))
def impar (f : ℕ → ℕ) (r : ℕ) :=
  if r%3=2 then peor f ((2*r-1)/3%6561) else 0
def vale (r : ℕ) :=
  r%3==0 || decide (
    250≤pasos r ∧ pasos r≤1000 ∧ 1250≤altura r ∧ altura r≤50000 ∧
    13*pasos r≤10*(habil pasos (2*r%19683)+impar pasos r) ∧
    1005*altura r≤594*habil altura (2*r%19683)+1355*impar altura r)
def parte (i : ℕ) := (List.range 729).all (fun j=>vale (729*i+j))

theorem clases : CodexBClasesCriticas.clases.all
    (fun a=>mascara.testBit (a.1%19683))=true := by decide +kernel

end CodexBTablaDeExpansion
#print axioms CodexBTablaDeExpansion.clases
#print axioms CodexBTablaDeExpansion.vale
"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", action="store_true", help="emite la tabla para Lean")
    args = p.parse_args()
    u, j = potencia(10, 10, 13, 1000)
    v, k = potencia(594, 1355, 1005, 50000)
    contrasta(u, 10, 10, 13, 250, 1000)
    contrasta(v, 594, 1355, 1005, 1250, 50000)
    assert 594**4 * 8 < 1000**4 and 1355**4 * 8 < 27*1000**4
    texto = lean(u, v)
    if args.lean:
        print(texto, end="")
        return
    assert texto == (BASE / "cruces/CodexBTablaDeExpansion.lean").read_text()
    print("Módulo", M, "para la prueba con", 2*M, "restos no divisibles por tres a diez tritos")
    print("Ramas descartadas si la preimagen tiene alguno de estos restos", sorted(BLOQUEADOS))
    print("Por pasos, iteraciones, mínimo y máximo", j, min(u), max(u))
    print("Por altura, iteraciones, mínimo y máximo", k, min(v), max(v))
    print("Comprobadas las dos desigualdades en todas las ramas admisibles")


if __name__ == "__main__":
    main()
