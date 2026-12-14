"""Imprime el certificado Lean de las clases de TRES_UNOS.md."""

from cotejar_tres_unos import cubrir


def emitir(x, a, hojas, nivel):
    sangria = "  " * nivel
    if (x, a) in hojas:
        z, c, j = hojas.pop((x, a))
        assert c % 2**j == 0
        print(f"{sangria}(.hoja {z} {c // 2**j} {j})")
    else:
        assert nivel <= 21
        print(f"{sangria}(.paridad")
        emitir(x, 2 * a, hojas, nivel + 1)
        emitir(x + a, 2 * a, hojas, nivel + 1)
        print(f"{sangria})")


def generar():
    print("""/- Generado por generar_tres_unos.py. No editar a mano. -/
import TresUnos

namespace TresUnos
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
""")
    restos = [r for r in range(3, 30) if r % 3]
    for r in restos:
        hojas = {(x, a): (z, c, j) for x, a, _, z, c, j, _, _ in
                 cubrir(r, 27, r, 27, 0, 21, 11)}
        print(f"def arbol{r} : Arbol :=")
        emitir(r, 27, hojas, 1)
        assert not hojas
        print(f"theorem control{r} : comprueba arbol{r} {r} 0 = true := by decide +kernel\n")
    print("""theorem cobertura (x : Nat) (hu : x % 3 ≠ 0) :
    Visita x 21 11 (max 7 (2*x+1)) := by
  by_cases hx : x < 3
  · rcases (show x = 1 ∨ x = 2 by omega) with h | h
    · subst x
      exact ⟨7,1,10,by decide⟩
    · subst x
      exact ⟨7,0,10,by decide⟩
  rw [Nat.max_eq_right (by omega : 7 ≤ 2*x+1)]
  let r := (x-3)%27 + 3
  let k := (x-3)/27
  have e : x = r + 2^0*27*k := by unfold r k; omega
  have hr : """, end="")
    print(" ∨ ".join(f"r = {r}" for r in restos) + " := by unfold r; omega")
    print("  rw [e]")
    print("  rcases hr with " + " | ".join("h" for _ in restos))
    for r in restos:
        print(f"  · rw [h]\n    exact correcto arbol{r} {r} 0 control{r} k")
    print("\nend TresUnos\n#print axioms TresUnos.cobertura")


if __name__ == "__main__":
    generar()
