import CodexBComunes18
import CodexBUveReal

/- Codex B · Si el camino de T termina alto y ha usado pocos
   impares, el camino clásico se mantuvo alto hasta ese momento.
   Los pasos pares finales permiten fijar el último descenso. -/
namespace CodexBAlturaClasica
open Salidas Reinicios IgualdadIdentitaria CodexBTrazo
variable {x y d w k i v : ℕ}

theorem todo (x d : ℕ) : iterar d x≤2^peso d x*x := by
  induction d generalizing x with
  | zero => simp [iterar,peso]
  | succ d ih =>
    rw [iterar,peso,add_comm (x%2),pow_add,mul_assoc]
    apply (ih (T x)).trans
    apply Nat.mul_le_mul_left
    by_cases g : x%2=0
    · rw [g,pow_zero,one_mul,T,ite_eq_left g]
      omega
    rw [show x%2=1 by omega,pow_one,T,ite_eq_right g]
    omega

theorem intermedio (x d : ℕ) (h : i≤d+peso d x) :
    iterar d x≤2^peso d x*camino i x := by
  induction d generalizing i x with
  | zero =>
    rw [peso] at h
    rw [show i=0 by omega]
    exact todo _ _
  | succ d ih =>
    rw [peso] at h
    by_cases p : i=0
    · rw [p];exact todo _ _
    by_cases q : i=1 ∧ x%2=1
    · apply (todo _ _).trans
      rw [q.1,camino_mas_uno,show camino 0 x=x by rfl,paso_impar q.2]
      exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1+x%2≤ i by omega)
    have a : camino (1+x%2) x=T x := by
      by_cases t : x%2=0
      · rw [t,add_zero,T,ite_eq_left t]
        exact paso_par t
      have e : x%2=1 := by omega
      rw [e,camino_mas_uno,camino_mas_uno,show camino 0 x=x by rfl,
        paso_impar e,paso_par (by omega),T,ite_eq_right t]
    rw [iterar,peso,camino_suma,a]
    exact (ih (T x) (by omega : k≤d+peso d (T x))).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem alto (t : Trazo d w x y) (f : 2^w*v<y) (h : i≤d+w) : v<camino i x := by
  obtain ⟨rfl,rfl⟩ := t
  exact Nat.lt_of_mul_lt_mul_left (f.trans_le (intermedio x d h))

theorem pares (h : i≤k) : camino i (2^k*x)=2^(k-i)*x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,pow_add,mul_assoc]
  have f := (nulo i (x:=2^i*(2^j*x)) (y:=2^j*x)).mpr rfl
  have e := CodexBUveReal.atajo (2^i*(2^j*x)) i
  rwa [f.2,add_zero,f.1] at e

theorem baja (t : Trazo d w x (2^k*y)) :
    camino (d+w+k) x=y := by
  rw [camino_suma,←t.2,CodexBUveReal.atajo,t.1,pares le_rfl,Nat.sub_self,pow_zero,one_mul]

theorem hasta (t : Trazo d w x (2^k*y)) (h : v<y) (l : w≤k) (q : i≤d+w+k) :
    v<camino i x := by
  rcases le_total i (d+w) with r|r
  · exact alto t ((Nat.mul_lt_mul_of_pos_left h (by positivity : 0<2^w)).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l))) r
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le r
  rw [camino_suma,←t.2,CodexBUveReal.atajo,t.1,pares (by omega : j≤k)]
  exact h.trans_le (Nat.le_mul_of_pos_left _ (by positivity))

end CodexBAlturaClasica

#print axioms CodexBAlturaClasica.intermedio
#print axioms CodexBAlturaClasica.baja
#print axioms CodexBAlturaClasica.hasta

