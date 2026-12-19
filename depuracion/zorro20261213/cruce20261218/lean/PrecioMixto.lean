import AnchoMixto

/-!
  La longitud de una cabecera común es a lo sumo doce veces el
  cuadrado del módulo. La comparación se hace antes de fijar el resto.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {L Q e h : ℕ}

theorem precio (hm : 0<m) (ht : 3^h≤m) (P : ℕ) (hs : 2^P*m≤M) :
    (P+h+m)*(6*3^P*m.totient)+2*3^(P+h) ≤ 12*M^2 := by
  have hl : h<m := (Nat.lt_pow_self (by decide : 1<3)).trans_le ht
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 1≤m from hm)
  have he : (6*(P+h+m)+2)*3^P ≤ 12*4^P*m := by
    calc
      _ ≤ (6*P+8+12*z)*3^P := Nat.mul_le_mul_right _ (by omega)
      _ = (6*P+8)*3^P + 12*z*3^P := by rw [add_mul]
      _ ≤ 12*4^P + 12*z*4^P :=
        Nat.add_le_add (comparar _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
      _ = _ := by rw [hz];ring
  calc
    _ ≤ (P+h+m)*(6*3^P*m)+2*(3^P*m) := by
      rw [pow_add]
      exact Nat.add_le_add (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.totient_le _))) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht))
    _ = (6*(P+h+m)+2)*3^P*m := by ring
    _ ≤ 12*4^P*m*m := Nat.mul_le_mul_right _ he
    _ = 12*(2^P*m)^2 := by rw [mul_pow,←pow_mul,Nat.mul_comm P 2,pow_mul];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)

theorem construir (hm : 0<m) (h2 : Nat.Coprime 2 m) (h3 : Nat.Coprime 3 m)
    (hs : 2^P*m≤M) :
    ∃ R, 0<R ∧ R≤2*M ∧ Completa m P (12*M^2) R := by
  have ht := Nat.totient_pos.mpr hm
  obtain ⟨h,u,hu,hv⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht.ne' 3 (by decide)
  have he : 3^h≤m :=
    (Nat.le_of_dvd ht (show 3^h ∣ m.totient from ⟨u,hv⟩)).trans (Nat.totient_le _)
  have hl : h<m := (Nat.lt_pow_self (by decide : 1<3)).trans_le he
  have hp : P+m≤M := by
    refine le_trans ?_ hs
    have hh := Nat.mul_le_mul_right m (show P+1≤2^P from Nat.lt_two_pow_self)
    rw [add_mul,one_mul] at hh
    have := Nat.le_mul_of_pos_right P hm
    omega
  exact ⟨P+h+m,by omega,by omega,cabecera (ancho hm h2 hv hu P) h3 (by omega)
    (precio hm he P hs)⟩

#print axioms precio
#print axioms construir
end
end Destino
