import TodasFuturas

/-!
  Se salta de cada mínimo futuro al mínimo que queda después de
  quitar su instante inicial. La cadena nunca retrocede.
-/
namespace Futuro
open Finset Filter Topology CollatzLocal CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage Ceiling
open Raices IgualdadIdentitaria Ratón.Tronco
open scoped Classical
noncomputable section
variable {a b c d e i j k m n x y z B D H K M N T : ℕ}
variable {p q ε : ℝ} {F G : ℕ → Prop} {S U : Finset ℕ}
set_option exponentiation.threshold 1000000

def siguiente (b : ℕ) := minimo (collatz b)
def periodo (b : ℕ) := ∃ d : ℕ, 0<d ∧ collatz^[d] b=b
def repite (x : ℕ) := ∃ i j : ℕ, i<j ∧ collatz^[i] x=collatz^[j] x

theorem avanza (b : ℕ) : ∃ i : ℕ, 0 < i ∧ collatz^[i] b=siguiente b := by
  obtain ⟨i,hi⟩ := fecha (collatz b)
  exact ⟨i+1,by omega,by rw [Function.iterate_succ_apply];exact hi⟩

theorem despues (b : ℕ) (hi : 0 < i) : siguiente b≤collatz^[i] b := by
  cases i with
  | zero => omega
  | succ i => rw [Function.iterate_succ_apply];exact baja _ _

theorem futuro_impar (hb : 0<b) (he : minimo x=b) : Odd b := by
  have h := posterior he 1
  rw [Function.iterate_one,collatz] at h
  rw [Nat.odd_iff]
  split at h <;> omega

theorem sobre (hb : 0<b) (he : minimo b=b) : b≤siguiente b ∧ siguiente b≤rim b := by
  have hc := futuro_impar hb he
  obtain ⟨i,_,hi⟩ := avanza b
  refine ⟨(posterior he i).trans_eq hi,(despues b (i:=2) (by decide)).trans_eq ?_⟩
  change collatz (collatz b) = _
  rw [collatz_of_odd hc,collatz,ite_eq_left (by have := Nat.odd_iff.mp hc;omega :
    (3*b+1)%2=0)]
  rfl

theorem luego (hb : Odd b) : Bottom (siguiente b) := by
  obtain ⟨i,hi,e⟩ := avanza b
  have h : ¬3 ∣ siguiente b := by
    rw [←e]
    cases i with
    | zero => omega
    | succ i => exact odd_stays_unit hb i
  exact unidad ((positivo_c hb.pos i).trans_eq e) h (x:=collatz b) rfl

theorem mismo_siguiente (b : ℕ) : Identicos b (siguiente b) := by
  obtain ⟨i,_,h⟩ := avanza b
  exact identicos.mpr ⟨i,0,h⟩

theorem fijo_periodico (hb : Bottom b) : siguiente b=b ↔ periodo b := by
  obtain ⟨i,hi,e⟩ := avanza b
  constructor
  · exact fun h => ⟨i,hi,e.trans h⟩
  rintro ⟨j,hj,he⟩
  exact le_antisymm ((despues b hj).trans_eq he) (sobre hb.1.pos (suelo hb)).1

theorem eleva_periodo (h : periodo b) (i : ℕ) : periodo (collatz^[i] b) := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨d,hd,?_⟩
  rw [←Function.iterate_add_apply,add_comm,Function.iterate_add_apply,he]

theorem toca (h : periodo b) (he : Identicos x b) : ∃ i, collatz^[i] x=b := by
  obtain ⟨d,hd,hb⟩ := h
  obtain ⟨i,j,hh⟩ := identicos.mp he
  have ha : ∀ k, collatz^[k*d] b=b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,Function.iterate_add_apply,hb,ih]
  refine ⟨j*d-j+i,?_⟩
  rw [Function.iterate_add_apply,hh,←Function.iterate_add_apply,
    Nat.sub_add_cancel (Nat.le_mul_of_pos_right j hd)]
  exact ha _

theorem alguna : repite x ↔ ∃ b, periodo b ∧ Identicos x b := by
  constructor
  · rintro ⟨i,j,hij,he⟩
    refine ⟨_,⟨j-i,by omega,?_⟩,identicos.mpr ⟨i,0,rfl⟩⟩
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel hij.le,he]
  rintro ⟨b,h,he⟩
  obtain ⟨i,hi⟩ := toca h he
  obtain ⟨d,hd,hb⟩ := h
  exact ⟨i,d+i,by omega,by rw [Function.iterate_add_apply,hi,hb]⟩

#print axioms avanza
#print axioms sobre
#print axioms luego
#print axioms fijo_periodico
#print axioms toca
#print axioms alguna
end
end Futuro
