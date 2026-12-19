import CosturaFases
import PadresCompletos

/-!
  Para cada clase de origen de salto 589824, se levanta el mismo
  sufijo hasta el tiempo logarítmico de la pareja n−1,n.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

open Fuse.Couple
variable {P : ℕ → Prop}

theorem afina (h : Summable (costeQ P)) (hw : 0<w) (c : ℕ) :
    Summable (costeQ (fun t => P (c+w*t))) := by
  have hi : Function.Injective (fun t : ℕ => c+w*t) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hw (Nat.add_left_cancel e)
  refine Summable.of_nonneg_of_le (coste_positivo _) ?_
    ((h.comp_injective hi).mul_left ((c+w:ℕ):ℝ))
  intro t
  simp only [Function.comp_apply]
  by_cases ht : P (c+w*t)
  · simp only [costeQ,ht,ite_true]
    rcases Nat.eq_zero_or_pos t with e|e
    · simp [e]; positivity
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_one]
    exact_mod_cast (show c+w*t≤(c+w)*t by
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ e) _)
  simp [costeQ,ht]

def sitio (r t : ℕ) := r+589824*t

theorem lectura16 (r t k : ℕ) (p : Pt) :
    walk (16+k) (sitio r t) p = walk k (r/65536+9*t) (walk 16 r p) := by
  rw [Parejas.concatena]
  have e : walk 16 (sitio r t) p = walk 16 r p := by
    rw [show sitio r t=2^16*(9*t)+r by unfold sitio; ring,periodo]
  rw [e,show sitio r t/2^16 = r/65536+9*t by unfold sitio; omega]

theorem reloj16 (ht : 0<t) (hr : r<589824) :
    16+Nat.log 2 t≤Nat.log 2 (sitio r t) ∧
    Nat.log 2 (sitio r t) < 16+Nat.log 2 t+5 := by
  have hu := Nat.lt_pow_succ_log_self (by decide : 1<2) t
  have hl := Nat.pow_log_le_self 2 ht.ne'
  constructor
  · apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add]
    unfold sitio
    omega
  apply Nat.log_lt_of_lt_pow (by unfold sitio; omega)
  rw [show 16+Nat.log 2 t+5=20+(Nat.log 2 t+1) by omega,pow_add]
  unfold sitio
  omega

theorem amplio (ht : 0<t) (hr : r<589824)
    (h : Parejas.abiertos (walk 16 r (0,0)) (walk 16 r (0,1)) 9 (r/65536) (B+4) t) :
    B < Parejas.diferencia (Nat.log 2 (sitio r t)) (sitio r t) := by
  let j := 16+Nat.log 2 t
  let k := Nat.log 2 (sitio r t)
  obtain ⟨hl,hu⟩ := reloj16 ht hr
  have he : B+4<gap (walk j (sitio r t) (0,0)) (walk j (sitio r t) (0,1)) := by
    unfold j
    rw [lectura16,lectura16]
    exact h
  let s := k-j
  have hs : k=j+s ∧ s≤4 := by unfold s k j; omega
  change B < Parejas.diferencia k _
  rw [←diferencia,hs.1,Parejas.concatena,Parejas.concatena _ s]
  have hh := Parejas.durante (walk j (sitio r t) (0,0)) (walk j (sitio r t) (0,1)) s
      (sitio r t/2^j)
  omega

theorem suficiente (ht : iterar 16 r≠iterar 16 (r+1)) :
    walk 16 r (0,0) ≠ walk 16 r (0,1) := by
  intro h
  have he := (palabra (x:=r) (k:=16) (p:=(0,0)) (q:=(0,1)) h (y:=r) rfl).1
  exact ht (by simpa only [levanta,add_zero] using he)

theorem vecino (hr : r<589824) (ht : iterar 16 r≠iterar 16 (r+1)) (B : ℕ) :
    ¬Summable (costeQ (fun t => let x := sitio r t
      B < Parejas.diferencia (Nat.log 2 x) x ∧ Parejas.distancia B (Nat.log 2 x) x)) := by
  intro hs
  apply Parejas.apertura (by decide : Odd 9) (r/65536) (B+4) (suficiente ht)
  refine suma_subconjunto ?_ (serie_union (Franja.finito 1) hs)
  intro t h
  rcases Nat.eq_zero_or_pos t with h0|hp
  · exact Or.inl (by omega)
  have hh := amplio hp hr h
  exact Or.inr ⟨hh,Parejas.log_lejos (by unfold sitio; omega) hh⟩

#print axioms afina
#print axioms lectura16
#print axioms reloj16
#print axioms amplio
#print axioms suficiente
#print axioms vecino
end
end Baile
