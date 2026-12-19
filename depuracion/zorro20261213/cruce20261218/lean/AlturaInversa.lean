import FuentesInversas

/-!
  La banda de origen controla también la altura del receptor.
  Se permite B hasta 64 veces la hoja. Esta relajación es útil al
  construir una fuente para el mínimo de una componente.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzPosDens Gate Passage Ceiling Five
variable {t N B z U M : ℕ} {S : Finset ℕ}
variable {θ : Prop} {l : BWord} {P : ℝ}

theorem Banda.crece (h : Banda u x r e X) : x≤X*u := by
  have hp : 2^e ≤ 3^r*X := by
    have he := h.der
    have hl := h.izq
    rw [Nat.mul_succ,Nat.mul_add] at he
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^r)
  rw [←Nat.mul_assoc]
  exact h.izq.trans (Nat.mul_le_mul_right u hp)

theorem precio_alto (h : Banda u x r e (2^19000)) (ht : Trace x t 9591 436430)
    (hu : u≤2^K*B) : t ≤ 2^(440229+K)*B := by
  have hm : (15201:ℝ)*Real.log 2 ≤ 9591*Real.log 3 := by
    linarith only [Real.log_two_lt_d9,Real.log_three_gt_d9]
  have hh := trace_height_of (A:=421229) (m:=15201) ht (by decide)
    (by simpa only [Nat.cast_ofNat] using hm)
  calc
    _ ≤ 2^421229*(2^19000*(2^K*B)) :=
      hh.trans (Nat.mul_le_mul_left _ (h.crece.trans (Nat.mul_le_mul_left _ hu)))
    _ = _ := by rw [← Nat.mul_assoc,← Nat.mul_assoc,←pow_add,←pow_add]

theorem precio_bajo (ht : Trace x t 9591 436430) (hx : B≤64*x) :
    2^400000 * B ≤ t := by
  refine (Nat.mul_le_mul_left _ hx).trans (le_trans ?_ (ht.lower (by decide)))
  rw [show 64=(2:ℕ)^6 by decide,←Nat.mul_assoc,←pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))

theorem dispuesto (h : Salida b B R u) (hb : Banda u x r e (2^19000))
    (hr : r≤420000) (hp : θ → 429591 ≤ R) (hx : B≤64*x)
    (ht : Trace x t 9591 436430) : ∃ k, Dispuesto θ B b (1+(r+9591)) k t := by
  obtain ⟨d,hd⟩ := h.paso
  have hc := hb.camino.trans ht
  refine ⟨_,hd.trans hc,aislado h.simple (trace_leads hc),precio_bajo ht hx,by omega,?_⟩
  intro ht i hi
  exact h.guardia (by have := hp ht;omega) hc (by omega)

theorem elevar (h : Salida b B R u) (hb : Banda u x r e X)
    (hr : r ≤ R) : B ≤ 64*x := by
  have hv := h.guardia hr hb.camino (Nat.zero_le r)
  rw [Function.iterate_zero_apply] at hv
  have hu := (impar_parte hb.camino.pos).2
  omega

#print axioms precio_alto
#print axioms precio_bajo
#print axioms dispuesto
#print axioms elevar
end
end Ratón.Tronco
