import DosRachasCima

/- Criba de F4-224. Un presupuesto de impares suficiente al terminar
   dos rachas con un único par deja libre toda la cola hasta el corte. -/
namespace DosRachasSigno
open Salidas Reinicios GiroMinimo

theorem libres (n j w z : Nat) (a : Bool)
    (h : 4961*(j+n)+7863 < 7863*w) :
    criba n j w a false z=true := by
  induction n generalizing j w a z with
  | zero => rfl
  | succ n ih =>
    have e : ¬w≤4961*j/7863+1 := by omega
    have f : ¬w<4961*(j+1)/7863+1 := by omega
    simp [criba,e,f]
    apply ih
    omega

theorem racha {k z t : Nat} (h : z+1=2^k*t)
    (n j w : Nat) (a p : Bool) :
    ∃ b, criba (k+n) j w a p z = criba n (j+k) (w+k)
          (if k=0 then a else false) b (iterar k z) ∧ (k=0 → b=p) ∧
          (0<k → (a=true ∨ p=false) → 4961*j+7863 < 7863*w → b=false) := by
  induction k generalizing z t j w a p with
  | zero => exact ⟨p,by simp [iterar],by simp,by simp⟩
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    have e : T z+1=2^k*(3*t) := by
      rw [Nat.mul_left_comm]
      exact vuelta1 _ _ h
    have b : z%2=1 := by omega
    rw [Nat.succ_add,criba,b,iterar]
    let c:= !a && (p || decide (w ≤ 4961 * j / 7863 + 1))
    obtain ⟨v,d,f,g⟩:=ih e (j+1) (w+1) false c
    refine ⟨v,?_,by omega,?_⟩
    · simp [c,show j+1+k=j+(k+1) by omega,show w+1+k=w+(k+1) by omega] at d ⊢
      exact d
    intro _ av ef
    have h : c=false := by
      rcases av with rfl|rfl <;> simp [c,show ¬w≤4961*j/7863+1 by omega]
    by_cases k0:k=0
    · exact (f k0).trans h
    exact g (by omega) (Or.inr h) (by omega)

theorem pasa {k m z a q : Nat} (h : z+1=2^k*a) (c : 3^k*a+1=2^(m+1)*q)
    (hk : 2≤k) (hm : 0<m) (w n : Nat) (b p : Bool) (hw : 11≤w)
    (tope : 4961*(16+(k+1+m+n))+7863 < 7863*(w+k+m)) :
    criba (k+1+m+n) 16 w b p z=true := by
  obtain ⟨v,e,_⟩:=racha h (m+n+1) 16 w b p
  have ini:=repetir vuelta1 k z a h
  rw [Nat.one_mul] at ini
  rw [Nat.pow_succ',Nat.mul_assoc] at c
  have par : iterar k z%2=0 := by omega
  have t : T (iterar k z)+1=2^m*q := by simp [T,par]; omega
  have alta : ¬w+k < 4961*(16+k+1)/7863+1 := by omega
  rw [show k+1+m+n = k+(m+n+1) by omega,e,ite_eq_right (by omega : k≠0),
      criba,par]
  simp only [show (0 == 0) = true by decide,alta,decide_false,Bool.false_and,Bool.or_self,
    Bool.not_false,Bool.true_and,Nat.add_zero]
  obtain ⟨s,r,_,g⟩:=racha t n (16+k+1) (w+k) true
    (v || decide (w+k≤4961*(16+k)/7863+1))
  rw [r,g hm (Or.inl rfl) (by omega)]
  apply libres
  omega

#print axioms libres
#print axioms racha
#print axioms pasa
end DosRachasSigno
