import ImparesSocio

/- Si el tramo final del origen es impar, el ancho necesario para el
   sitio opuesto se puede reducir de 3^h a 2^h, donde h cuenta pares. -/
namespace RelojPar
open Salidas Reinicios Cota

def banda (h u z : ℕ) : Prop :=
  3^h*(u+1) ≤ z+2^h ∧ z < 3^h*(u+1)

def cierre (a u W : ℕ) : Prop :=
  ∀ z n h, 0 < z → banda h u (iterar n z) →
    a ≤ z ∧ (z*3^W < 2^16*(u+1) → 2^16*3^peso n z ≤ 2^n*3^(W+h))

variable {i n v u z x h B p y a W t c : ℕ}

theorem altos (i x : ℕ) :
    2^i * (iterar i x+1) ≤ 3^peso i x * (x+2^(i-peso i x)) := by
  induction i generalizing x with
  | zero => simp [iterar,peso]
  | succ i ih =>
    have m := tope i (T x)
    have d := ih (T x)
    rw [iterar,peso,pow_succ',mul_assoc,pow_add,mul_comm (3^(x%2)),mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ d) ?_
    rw [mul_left_comm]
    apply Nat.mul_le_mul_left
    have l : 0 < 2^(i-peso i (T x)) := by positivity
    rcases Nat.mod_two_eq_zero_or_one x with b|b
    · rw [b,zero_add,pow_zero,one_mul,show i+1-peso i (T x)=i-peso i (T x)+1 by omega,
        pow_succ]
      have e : 2*T x=x := by simp [T,b]; omega
      omega
    · rw [b,pow_one,show i+1-(1+peso i (T x))=i-peso i (T x) by omega]
      have e : 2*T x=3*x+1 := by simp [T,b]; omega
      omega

theorem estrecha (r : x+1=2^i*v) (e : iterar i z = iterar i x) :
    banda (i-peso i z) x z := by
  refine ⟨?_,(ImparesSocio.intervalo r e).2⟩
  have f := altos i z
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^peso i z)
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (tope _ _)]
  rw [e,ImparesSocio.racha r] at f
  rw [r,mul_left_comm]
  exact f

theorem mira (q : banda h u (iterar n z))
    (l : 2^n*3^(W+h) < 2^16*3^peso n z) :
    z*3^W < 2^16*(u+1) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=3^peso n z)
  calc
    _ = 3^peso n z*z * 3^W := by ring
    _ ≤ 2^n*iterar n z*3^W := Nat.mul_le_mul_right _ (BasesPadres.cota n z)
    _ < 2^n*(3^h*(u+1))*3^W := by gcongr; exact q.2
    _ = (2^n*3^(W+h))*(u+1) := by rw [pow_add]; ring
    _ < (2^16*3^peso n z)*(u+1) := by gcongr
    _ = _ := by ring

#print axioms altos
#print axioms estrecha
#print axioms mira
end RelojPar
