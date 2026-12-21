import Diecinueve

/- Dividir la verificación de un ancho concreto en intervalos independientes
   permite mantener acotada la memoria de cada reducción del núcleo. -/
namespace ImparesSocio

def Trozo (B L a b : ℕ) := ∀ r, a≤r → r<b → acepta B L r true = false

theorem trozo {B L a b : ℕ}
    (h : (List.range (b-a)).all (fun i => !acepta B L (a+i) true) = true) :
    Trozo B L a b := by
  intro r hr hb
  have g := List.all_eq_true.mp h (r-a) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le hr] using g

theorem une {B L a b c : ℕ} (p : Trozo B L a b) (q : Trozo B L b c) :
    Trozo B L a c := by
  intro r hr lr
  by_cases e : r<b
  · exact p r hr e
  · exact q r (by omega) lr

theorem completa {B L b : ℕ} (p : Trozo B L 0 b)
    (hb : 2^L/3^B < b) {r s H : ℕ} (h : Centro B H L r s) : False := by
  have a : r ≤ 2^L / 3^B :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (acotado h).le
  have g := (verifica (B:=B) (L:=L) (r:=r) true).mpr ⟨s,reducir h⟩
  rw [p _ (by omega) (by omega)] at g
  contradiction

end ImparesSocio
