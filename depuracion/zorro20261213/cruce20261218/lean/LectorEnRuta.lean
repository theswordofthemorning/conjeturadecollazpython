import EnsayoVentanas

/-!
  El error de reiniciar un lector es a lo sumo una unidad. Se incluye
  esa unidad en el coste para poder concatenar sin error adicional.
-/
namespace Baile.Ruta
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve Ritmo Auditoria Salidas
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y z h H : ℕ} {ε u v : ℝ} {S : Finset ℕ}

structure Lector where
  cuenta : ℕ → ℕ → ℕ
  media : ℝ
  min : 0≤media
  max : media≤1
  cota : ∀ x n, cuenta x n≤n
  suma : ∀ x a n, cuenta x (a+n) ≤ cuenta x a+cuenta (advance x a) n ∧
    cuenta x a+cuenta (advance x a) n ≤ cuenta x (a+n)+1

namespace Lector
variable (L : Lector)

def error (x n : ℕ) := |(L.cuenta x n:ℝ)-n*L.media|
def conBorde (x n : ℕ) := if n=0 then (0:ℝ) else L.error x n+1

theorem borde (x n : ℕ) : L.conBorde x n ≤ 2*n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [conBorde]
  have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu : (L.cuenta x n:ℝ)≤n := by exact_mod_cast L.cota x n
  have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) L.min
  have he := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) n) L.max
  have h1 : L.error x n ≤ n := abs_le.mpr (by
    constructor <;> linarith only [hu,hh,he,Nat.cast_nonneg (α:=ℝ) (L.cuenta x n)])
  simp only [conBorde,ite_eq_right hn.ne']
  linarith

theorem agrega (x a n : ℕ) :
    L.conBorde x (a+n) ≤ L.conBorde x a+L.conBorde (advance x a) n := by
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp [conBorde,advance]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [conBorde]
  obtain ⟨ht,he⟩ := L.suma x a n
  have h0 : (L.cuenta x (a+n):ℝ) ≤ L.cuenta x a+(L.cuenta (advance x a) n:ℝ) := by
    exact_mod_cast ht
  have h1 : (L.cuenta x a:ℝ)+L.cuenta (advance x a) n ≤ (L.cuenta x (a+n):ℝ)+1 := by
    exact_mod_cast he
  have h2 (z i : ℕ) : -(L.error z i) ≤ (L.cuenta z i:ℝ)-i*L.media ∧
      (L.cuenta z i:ℝ)-i*L.media≤L.error z i := abs_le.mp le_rfl
  simp only [conBorde,ite_eq_right hn.ne',ite_eq_right ha.ne',ite_eq_right (by omega : a+n≠0)]
  apply le_sub_iff_add_le.mp
  rw [error,abs_le,Nat.cast_add]
  constructor <;> linarith only [h0,h1,h2 x a,h2 (advance x a) n]

def medida : Medida where
  valor := L.conBorde
  acotada := L.borde
  une := L.agrega

theorem pase {α : Type} (J : Juego α) (s : α)
    (hs : ∀ n x, J.saldo s n x ≤ (L.cuenta x n:ℝ)-n*L.media ∧
      (L.cuenta x n:ℝ)-n*L.media ≤ J.saldo s n x+1) :
    L.medida.Ensayo 2 := by
  apply por_juego J s
  intro x n hn
  change L.conBorde x n ≤ _
  rw [conBorde,ite_eq_right hn.ne']
  apply le_sub_iff_add_le.mp
  rw [error,abs_le]
  constructor <;> linarith only [hs n x,le_abs_self (J.saldo s n x),neg_le_abs (J.saldo s n x)]

theorem aplica (hz : L.medida.Normal x)
    (hq : ∀ i, i < a+n → (rango x)^30 ≤ advance x i) :
    L.error (advance x a) n ≤ 65536*radio (rango (rango x)) n := by
  refine le_trans ?_ (hz a n hq)
  change _ ≤ L.conBorde _ _
  cases n with
  | zero =>
    have := L.cota (advance x a) 0
    simp [error,conBorde,Nat.eq_zero_of_le_zero this]
  | succ n => simp [conBorde]
end Lector

#print axioms Lector.borde
#print axioms Lector.agrega
#print axioms Lector.pase
#print axioms Lector.aplica
end
end Baile.Ruta
