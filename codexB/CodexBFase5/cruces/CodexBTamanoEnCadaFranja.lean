import CodexBCopiaDeTodosLosConos

/- Codex B · R297. Los exponentes certificados para el número
   de antepasadas se conservan en cada franja, incluso al
   imponer cualquier resto de un módulo fijo. -/
namespace CodexBTamanoEnCadaFranja
open Finset Classical
open CodexBCopiaDeTodosLosConos (banda grupo Reparte todos abierto)
open IndiceOnce.Conos (Cuenta Pesos Finita uniforme pequena nueve noventaUno)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {M a m Y y C p q t D A B E K L n : ℕ} {v : ℕ → ℕ}
set_option maxHeartbeats 1600000

def Cota (p q K L : ℕ) :=
  ∀ y n, y%3≠0 → 43*y≤n → L^q*n^p < (5*K*Cuenta y n)^q*(43*y)^p

theorem tabla (w : Pesos p q D A B E) (f : Finita t D A B E K v)
    (l : ∀ j, j<3*t → L≤v j) : Cota p q K L :=
  fun _ _ r h=>uniforme r w f l h

theorem tres : Cota 3 5 1867 542 := by
  have w : Pesos 3 5 16777216 7302707 14117462 21398072 :=
    ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
  apply tabla w pequena
  have a : ∀ i : Fin 9, 542≤nueve i.val := by decide +kernel
  exact fun j l=>a ⟨j,l⟩

def Grande (v : ℕ → ℕ) :=
  Finita 387420489 16777216 4751659 12912955 24264030 8387342 v ∧
  ∀ j, j<1162261467 → 2127≤v j

theorem noventa_uno (h : Grande v) : Cota 91 100 8387342 2127 :=
  tabla noventaUno h.1 h.2

theorem franja (g : Cota p q K L) (r : Reparte M m C) (l : a<M) (e : y%3≠0)
    (b : 43*y≤Y/C) : L^q*(Y/C)^p < (5*K* #(grupo M a m Y y))^q*(43*y)^p :=
  (g y _ e b).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (r a l Y y)) _))

theorem minimo (g : Cota p q K L) (r : Reparte M m C) (l : a<M) (e : y%3≠0)
    (b : 43*y≤Y/C) {F : ℕ → Prop}
    (h : ∀ z∈banda M a m Y, Identicos y z → F z) :
    L^q*(Y/C)^p < (5*K* #((banda M a m Y).filter F))^q*(43*y)^p :=
  (g y _ e b).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (abierto r l h)) _))

theorem libre (c : 0<M) (u : 0<m) : ∃ C, 0<C ∧ ∀ a<M, ∀ Y y, y%3≠0 → 43*y≤Y/C →
    542^5*(Y/C)^3 < (9335* #(grupo M a m Y y))^5*(43*y)^3 := by
  obtain ⟨C,b,r⟩ := todos c u
  exact ⟨C,b,fun _ l _ _ e h=>franja tres r l e h⟩

end CodexBTamanoEnCadaFranja
#print axioms CodexBTamanoEnCadaFranja.tabla
#print axioms CodexBTamanoEnCadaFranja.tres
#print axioms CodexBTamanoEnCadaFranja.noventa_uno
#print axioms CodexBTamanoEnCadaFranja.franja
#print axioms CodexBTamanoEnCadaFranja.minimo
#print axioms CodexBTamanoEnCadaFranja.libre

