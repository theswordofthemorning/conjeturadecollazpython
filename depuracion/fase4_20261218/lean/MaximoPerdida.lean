import CorreccionMedia

/- Al elegir un máximo de la pérdida hasta la fecha del corte,
   ninguna cola del prefijo tiene factor real mayor que uno. -/
namespace MaximoPerdida
open Salidas Reinicios Finset CorreccionMedia
variable {x y a m j w : ℕ} {s : Finset ℕ}

def Corta (j x : ℕ) : Prop :=
  ∀ i k, i+k=j → factor k (iterar i x) ≤ 2^k

theorem comparacion : Corta j x ↔ ∀ i≤j, 2^i*factor j x ≤ 2^j*factor i x := by
  have une (i k : ℕ) : factor (i+k) x = factor i x * factor k (iterar i x) := by
    unfold factor
    rw [Cota.sumaPeso,pow_add]
  constructor
  · intro h i hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [une,pow_add,mul_assoc,←mul_assoc (2^i),mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (h i k rfl)).trans_eq (mul_comm _ _))
  · intro b i k e
    subst j
    have t := b i (by omega)
    rw [une,pow_add,mul_assoc (2^i) (2^k),mul_comm (2^k)] at t
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left t (by positivity))
      (by unfold factor; positivity)

theorem resto_corto (h : Corta j x) : 2*resto j x ≤ j*2^j := by
  induction j generalizing x with
  | zero => simp [resto,factor,iterar,peso]
  | succ j ih =>
    have t : Corta j (T x) := by
      intro i k e
      exact h (i+1) k (by omega)
    have s : factor j (T x) ≤ 2^j := t 0 j (by omega)
    have c := ih t
    rw [(descomponer j x).2,show (j+1)*2^(j+1)=2*(j*2^j)+2*2^j by rw [pow_succ];ring]
    rcases Nat.mod_two_eq_zero_or_one x with e|e <;> rw [e] <;> simp only [zero_mul,one_mul] <;> omega

theorem soporte (h : Corta j x) (f : peso j x=w) (l : a≤x) (g : x<a+2^m) :
    3^w*a ≤ 2^j*iterar j x ∧
    2*(2^j*iterar j x) ≤ 2*(3^w*(a+2^m)) + j*2^j := by
  have d := resto_corto h
  have e := afin j x
  rw [factor,f] at e
  have u := Nat.mul_le_mul_left (3^w) l
  have v := Nat.mul_le_mul_left (3^w) g.le
  omega

theorem largo
    (h : ∀ x∈s, Corta j x ∧ peso j x=w ∧ iterar j x=y) :
    2 * 3^w * (#s - 1) ≤ j * 2^j := by
  rcases s.eq_empty_or_nonempty with b|b
  · simp [b]
  let a := s.min' b
  let z := s.max' b
  obtain ⟨c,p,q⟩ := h a (min'_mem s b)
  obtain ⟨_,u,v⟩ := h z (max'_mem s b)
  have f := afin j a
  have e := afin j z
  have k := resto_corto c
  rw [factor,p,q] at f
  rw [factor,u,v] at e
  have d : s ⊆ Icc a z := fun x hx => mem_Icc.mpr ⟨min'_le _ x hx,le_max' _ x hx⟩
  have t := card_le_card d
  rw [Nat.card_Icc] at t
  have n : a≤z := min'_le _ _ (max'_mem s b)
  have r := Nat.mul_le_mul_left (3^w) (show a+(#s-1) ≤ z by omega)
  rw [mul_add] at r
  rw [mul_assoc]
  omega

end MaximoPerdida

#print axioms MaximoPerdida.comparacion
#print axioms MaximoPerdida.resto_corto
#print axioms MaximoPerdida.soporte
#print axioms MaximoPerdida.largo
