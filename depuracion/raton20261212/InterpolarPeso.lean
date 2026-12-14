/- Alcanzar un peso exacto en un antepasado de coste acotado. -/
import PotencialInverso

namespace InterpolarPeso
open Salidas TresUnos PotencialInverso

theorem precio_inicial {w d : Nat} (h : 5*w ≤ 2*d+13) :
    3^w ≤ 27*2^d := by
  have h₁ := Nat.pow_le_pow_right (by decide : 0<3) (show w ≤ 3+(w-3) by omega)
  have h₂ := Nat.pow_le_pow_left (by decide : 3≤2^2) (w-3)
  rw [Nat.pow_add] at h₁
  rw [← Nat.pow_mul] at h₂
  exact Nat.le_trans h₁ (Nat.mul_le_mul_left (3^3)
    (Nat.le_trans h₂ (Nat.pow_le_pow_right (by decide) (by omega))))

theorem paso_con_cupo {x w d : Nat} (hx : x%3≠0) (hd : 5*w+P x ≤ 2*(d+1)+13) :
    ∃ y, y%3≠0 ∧ T y=x ∧ y%2 ≤ w ∧ 5*(w-y%2)+P y ≤ 2*d+13 := by
  by_cases hw : w=0
  · have hy : (2*x)%3 ≠ 0 := by omega
    have := (previo hy).1
    exact ⟨2*x,hy,paso x (Or.inl rfl),by omega,by omega⟩
  obtain ⟨y,hy,ht,hp⟩ := (previo hx).2
  exact ⟨y,hy,ht,by omega,by omega⟩

theorem quitar_ultimo (h x : Nat) : peso (h+1) x ≤ peso h x + 1 := by
  rw [InicioTernario.peso_suma]
  exact Nat.add_le_add_left (PruebaM.peso_le 1 _) _

theorem coste {y z w d x : Nat} (ht : T y=x) (hy : y%2≤w)
    (hp : 3^(w-y%2)*z ≤ 27*2^d*y) :
    3^w*z ≤ 27*2^(d+1)*x := by
  have h : 3^(y%2)*y ≤ 2*x := by
    unfold T at ht
    split at ht
    · rw [show y%2=0 by omega, Nat.pow_zero,Nat.one_mul]; omega
    · rw [show y%2=1 by omega, Nat.pow_one]; omega
  have he := Nat.mul_le_mul_left (3^(y%2)) hp
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le hy,
      Nat.mul_left_comm (3^(y%2))] at he
  rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_assoc (27*2^d)]
  exact Nat.le_trans he (Nat.mul_le_mul_left _ h)

theorem interpolar_aux {j q d w x : Nat} (hx : x%3≠0) (hl : d ≤ j)
    (hd : 5*w+P x ≤ 2*d+13) (hi : peso (j-d) x+w ≤ q) (hs : q ≤ peso j x) :
    ∃ y, y%3≠0 ∧ peso j y=q ∧ 3^w*y ≤ 27*2^d*x ∧ ∃ a, a≤d ∧ iterar a y=x := by
  induction d generalizing w x with
  | zero =>
    simp only [Nat.sub_zero] at hi
    exact ⟨x,hx,by omega,Nat.mul_le_mul_right x (precio_inicial (by omega)),0,by omega,rfl⟩
  | succ d ih =>
    by_cases hq : peso j x=q
    · exact ⟨x,hx,hq,Nat.mul_le_mul_right x (precio_inicial (by omega)),0,by omega,rfl⟩
    obtain ⟨y,hy,ht,hw,hm⟩ := paso_con_cupo hx hd
    have hi' : peso (j-d) y+(w-y%2) ≤ q := by
      rw [show j-d=j-(d+1)+1 by omega,peso,ht]
      omega
    have hs' : q ≤ peso j y := by
      have hu : peso j x ≤ peso (j-1) x+1 := by
        simpa only [show j-1+1=j by omega] using quitar_ultimo (j-1) x
      have he : peso j y = peso (j-1) x+y%2 := by
        conv => lhs; arg 1; rw [show j=j-1+1 by omega]
        rw [peso,ht]
      omega
    obtain ⟨z,hz,hp,hc,a,ha,he⟩ := ih hy (by omega) hm hi' hs'
    refine ⟨z,hz,hp,coste ht hw hc,a+1,by omega,?_⟩
    rw [sumar,he]
    exact ht

theorem interpolar {j q d w x : Nat} (hx : x%3≠0) (hl : d ≤ j)
    (hd : 5*w ≤ 2*d) (hi : peso (j-d) x+w ≤ q) (hs : q ≤ peso j x) :
    ∃ y, y%3≠0 ∧ peso j y=q ∧ 3^w*y ≤ 27*2^d*x ∧ ∃ a, a≤d ∧ iterar a y=x := by
  have := (previo hx).1
  exact interpolar_aux hx hl (by omega) hi hs

#print axioms interpolar
end InterpolarPeso
