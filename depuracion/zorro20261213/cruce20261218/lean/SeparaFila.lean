import ColaPareja

/-!
  La divergencia se mantiene al imponer la fila de Victus 2, ambos
  rápidos y un desnivel tan grande como se quiera. Aquí se cobra sólo
  el desacuerdo a tiempo igual, sin declarar separación permanente.
-/
namespace Parejas
open Fuse Fuse.Linear Fuse.Couple Finset Auditoria TresPistas Fibras Salidas
open scoped Classical

def izq := walk 5 10 (0,0)
def der := walk 5 10 (0,1)

theorem cinco : izq = (1,1) ∧ der = (3,10) := by decide +kernel

theorem lee (x : ℕ) (p : Pt) :
    walk 5 (96*x+74) p = walk 5 10 p := by
  rw [show 96*x+74=2^5*(2+3*x)+10 by ring,periodo]

theorem separadas {x B : ℕ} (hx : 0<x) (h : abiertos izq der 3 2 (B+3) x) :
    B < diferencia (Nat.log 2 (96*x+74)) (96*x+74) := by
  let y := 96*x+74
  let k := Nat.log 2 x
  let l := Nat.log 2 y
  have hu := Nat.lt_pow_succ_log_self (by decide : 1<2) x
  have hl : 5+k ≤ l := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add]
    have := Nat.pow_log_le_self 2 hx.ne'
    unfold y k
    omega
  have ht : l < 5+k+4 := by
    apply Nat.log_lt_of_lt_pow (by unfold y; omega)
    rw [show 5+k+4=8+(Nat.log 2 x+1) by unfold k; omega,pow_add]
    unfold y
    omega
  let d := l-(5+k)
  have hd : l=5+k+d := by unfold d; omega
  have lectura (p : Pt) :
      walk (5+k) y p = walk k (2+3*x) (walk 5 10 p) := by
    rw [concatena,lee,show y/2^5=2+3*x by unfold y; omega]
  have h1 : B+3 < gap (walk (5+k) y (0,0)) (walk (5+k) y (0,1)) := by
    rw [lectura,lectura]
    exact h
  change B < diferencia l y
  rw [←TresPistas.diferencia,hd,concatena,concatena _ d]
  have h2 := durante (walk (5+k) y (0,0)) (walk (5+k) y (0,1)) d (y/2^(5+k))
  omega

def a_tiempo (B q : ℕ) :=
  q%24=19 ∧ extremos B q

theorem fila (B : ℕ) : ¬ Summable (costeQ (a_tiempo B)) := by
  intro hs
  have hd : izq≠der := by rw [cinco.1,cinco.2]; decide
  have ht : Summable (costeQ (fun q => a_tiempo B q ∨ ¬Ambos q)) :=
    serie_union hs descartar
  have hi : Function.Injective (fun x : ℕ => 24*x+19) := by intro a b h; dsimp at h; omega
  apply apertura (by decide : Odd 3) 2 (B+3) hd
  refine Summable.of_nonneg_of_le (coste_positivo _) ?_ ((ht.comp_injective hi).mul_left 43)
  intro x
  rw [Function.comp_apply]
  by_cases h : abiertos izq der 3 2 (B+3) x
  · rcases Nat.eq_zero_or_pos x with hx|hx
    · subst x
      simpa [costeQ] using mul_nonneg (by norm_num : (0:ℝ)≤43)
        (coste_positivo (fun q => a_tiempo B q ∨ ¬ Ambos q) 19)
    have he : a_tiempo B (24*x+19) ∨ ¬Ambos (24*x+19) := by
      by_cases ha : Ambos (24*x+19)
      · left
        refine ⟨by omega,ha,?_⟩
        rw [show 4*(24*x+19)-2=96*x+74 by omega]
        have hh := separadas hx h
        exact ⟨hh,log_lejos (by omega) hh⟩
      exact .inr ha
    simp only [costeQ,h,ite_true,ite_eq_left he]
    rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (by omega : 24*x+19 ≤ 43*x)
  simp only [costeQ,ite_eq_right h]
  split <;> positivity

#print axioms cinco
#print axioms lee
#print axioms separadas
#print axioms fila
end Parejas
