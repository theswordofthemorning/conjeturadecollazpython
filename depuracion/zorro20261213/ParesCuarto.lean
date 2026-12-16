/- Una racha de pares simultáneos divide la diferencia entera por dos.
   Si llega a cero, se han igualado tanto las cuentas como los sitios. -/
import TerminoCuarto

namespace ParesCuarto
open TerminoCuarto Salidas Reinicios
set_option maxHeartbeats 1800000
attribute [local irreducible] iterar peso T

theorem orden {u v : Int} {a b : Nat} (r : u%3≠0) (e : 3^a*u=3^b*v) : b≤a := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨k,t⟩ := Nat.exists_eq_add_of_le (show a+1≤b by omega)
  rw [t,show a+1+k=a+(k+1) by omega,Int.pow_add,Int.mul_assoc] at e
  have z : (0:Int)<3^a := Int.pow_pos (by decide)
  have g := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt z) e
  rw [Int.pow_succ',Int.mul_assoc] at g
  omega

theorem nulo {t a b x y X Y d : Nat} {C D : Int}
    (f : Firma t a C) (g : Firma t b D)
    (p : Realiza t a x X C) (q : Realiza t b y Y D)
    (h : 4*(y:Int)+1=3^d*(4*x+1))
    (z : 3^a*(Y:Int)=3^(d+b)*(X:Int)) :
    a=d+b ∧ X=Y := by
  have e : 3^a*D=3^(d+b)*C := by
    unfold Realiza at p q
    rw [h] at q
    have l := congrArg (fun r => (3:Int)^a*r) q
    have r := congrArg (fun u => (3:Int)^(d+b)*u) p
    have s := congrArg (fun v => (4:Int)*2^t*v) z
    rw [Int.pow_add] at r s ⊢
    grind
  have m := orden (unidad g).1 e
  have n := orden (unidad f).1 e.symm
  have e1 : a=d+b := by omega
  rw [←e1] at z
  have z1 : (0:Int)<3^a := Int.pow_pos (by decide)
  have := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt z1) z
  exact ⟨e1,by omega⟩

theorem rachas (g w : Nat → Nat) (L : Nat) {t : Nat}
    (tam : ∀ i≤t, 0<g i ∧ g i≤2^L)
    (regla : ∀ i<t, w i<w (i+1) ∨ (w i=w (i+1) ∧ g i=2*g (i+1))) :
    t≤w t*(L+1)+L ∧ 2^(t-w t*(L+1))*g t≤2^L := by
  induction t with
  | zero => exact ⟨by omega,by simpa using (tam 0 (by omega)).2⟩
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (fun i p => tam i (by omega)) (fun i p => regla i (by omega))
    obtain ⟨p,q⟩ := tam (t+1) (by omega)
    rcases regla t (by omega) with r|⟨r,h⟩
    · have m := Nat.mul_le_mul_right (L+1) r
      rw [Nat.succ_mul] at m
      exact ⟨by omega,by rw [Nat.sub_eq_zero_of_le (by omega : t+1≤w (t+1)*(L+1))]; simpa⟩
    rw [r,h] at b
    have c : 2^(t+1-w (t+1)*(L+1))*g (t+1)≤2^L := by
      have k := Nat.pow_le_pow_right (n:=2) (by decide)
        (show t+1-w (t+1)*(L+1)≤t-w (t+1)*(L+1)+1 by omega)
      rw [Nat.pow_succ] at k
      rw [← Nat.mul_assoc] at b
      exact Nat.le_trans (Nat.mul_le_mul_right _ k) b
    have u := Nat.le_trans (Nat.le_mul_of_pos_right _ p) c
    refine ⟨?_,c⟩
    apply Nat.le_of_not_gt
    intro h1
    have k := Nat.pow_le_pow_right (n:=2) (by decide)
      (show L+1≤t+1-w (t+1)*(L+1) by omega)
    rw [Nat.pow_succ] at k
    have := Nat.two_pow_pos L
    omega

theorem margen {A h t w : Nat} (p : 100≤A) (a : 16*A^2≤h)
    (b : h≤t+A) (c : w≤2*A) (l : t≤w*(4*A+2)+(4*A+1)) : False := by
  have k := Nat.mul_le_mul_right (4*A+2) c
  have e := Nat.mul_le_mul_right A p
  rw [Nat.pow_two] at a
  rw [Nat.mul_add (2*A),←Nat.mul_assoc (2*A) 4] at k
  rw [show 2*A*4*A=8*(A*A) by grind] at k
  omega

theorem coeficientes : 800*33≤2^16 ∧ 3*484*6^14<2^(32*5) := by decide +kernel

#print axioms orden
#print axioms nulo
#print axioms rachas
#print axioms margen
#print axioms coeficientes
end ParesCuarto
