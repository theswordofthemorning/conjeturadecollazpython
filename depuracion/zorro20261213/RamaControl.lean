/- Corrección de la lectura por inversas. El término variable se conserva
   en cada paso, así que la prueba sirve para todos los levantamientos. -/
import RamaCortes
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 6000000

theorem cabe {h j p m i : Nat} (w : peso i m ≤ p)
    (c : 2^(j+i)*3^(p-peso i m) ≤ 9*2^h) : j+p ≤ h+3 := by
  have t := cantidad i m
  have u := Nat.pow_le_pow_left (by decide : 2≤3) (p-peso i m)
  have v := Nat.le_trans (Nat.mul_le_mul_left _ u) c
  rw [← Nat.pow_add] at v
  apply Classical.byContradiction
  intro no
  have a := Nat.pow_le_pow_right (n:=2) (by decide) (show h+4 ≤ j+i+(p-peso i m) by omega)
  rw [Nat.pow_add,show 2^4=16 by decide] at a
  have := Nat.two_pow_pos h
  omega

theorem correcta {h r k j p y m i t : Nat} (a : limpia h r k j p y = true)
    (l : iterar i m = y + 2^j*3^p*t) (w : peso i m ≤ p)
    (c : 2^(j+i)*3^(p-peso i m) ≤ 9*2^h) :
    r ≠ 0 ∧ m = r+9*2^h*t ∧ j+i = h := by
  induction k generalizing i j p y with
  | zero => simp [limpia] at a
  | succ k ih =>
    have b := cabe w c
    rw [limpia, if_neg (by omega)] at a
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at a
    obtain ⟨⟨salida,par⟩,impar⟩ := a
    cases i with
    | zero =>
      simp only [peso, Nat.sub_zero, Nat.add_zero] at c
      rcases salida with menor | ⟨⟨⟨rfl,rfl⟩,rfl⟩,u⟩
      · omega
      rw [iterar, show 3^2=9 by decide, Nat.mul_comm (2^j) 9] at l
      exact ⟨u,l,rfl⟩
    | succ i =>
      rw [(ultimo i m).1] at l
      rw [(ultimo i m).2] at w c
      rw [show j+i.succ=j+1+i by omega] at c ⊢
      rcases marcha (iterar i m) with ⟨e,f⟩|⟨e,f⟩
      · rw [e, Nat.add_zero] at w c
        apply ih par _ w c
        rw [f,l,Nat.mul_add,Nat.pow_succ']
        ac_rfl
      · have pos : 0<p := by omega
        obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
        subst p
        rw [e, Nat.succ_eq_add_one q, Nat.add_sub_add_right] at c
        rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm (2^j) 3, Nat.mul_assoc 3,
            Nat.mul_assoc 3] at l
        have u : y%3=2 := by omega
        rcases impar with (no|no)|inv
        · omega
        · omega
        rw [Nat.succ_eq_add_one q, Nat.add_sub_cancel] at inv
        refine ih inv ?_ (by omega) c
        simp only [Nat.pow_succ', Nat.mul_assoc] at l ⊢
        omega

theorem leer {h r k p y m j t : Nat} (b : limpia h r k 0 p y = true)
    (a : Alcanza h p (y+3^p*t) m j) : r ≠ 0 ∧ m=r+9*2^h*t ∧ j=h := by
  have u := correcta (m:=m) (i:=j) (t:=t) b (by simpa using a.1) a.2.1 (by simpa using a.2.2)
  simpa using u

#print axioms cabe
#print axioms correcta
#print axioms leer
end RamaImpar
