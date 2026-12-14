/- Control de potencias en un rango finito por un recorrido monótono. -/
import MargenEjemplos
namespace SeparacionP

def recorrido : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => true
  | n+1,D,A,B =>
    if A*(D+1)≤B*D then recorrido n D (A*2) B
    else if B*(D+1)≤A*D then recorrido n D A (B*3)
    else false

def Distancia (D A B : Nat) := A*(D+1)≤B*D ∨ B*(D+1)≤A*D ∨ A=B

theorem recorrer {n D A B : Nat} (h : recorrido n D A B=true)
    (i j : Nat) (hi : i+j<n) : Distancia D (A*2^i) (B*3^j) := by
  induction n generalizing A B i j with
  | zero => omega
  | succ n ih =>
    rw [recorrido] at h
    split at h
    next hl =>
      cases i with
      | zero =>
        rw [Nat.pow_zero,Nat.mul_one]
        exact Or.inl (Nat.le_trans hl (Nat.mul_le_mul_right _
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))))
      | succ i =>
        rw [Nat.pow_succ',←Nat.mul_assoc]
        exact ih h _ _ (by omega)
    split at h
    next hl =>
      cases j with
      | zero =>
        rw [Nat.pow_zero,Nat.mul_one]
        exact Or.inr (Or.inl (Nat.le_trans hl (Nat.mul_le_mul_right _
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))))
      | succ j =>
        rw [Nat.pow_succ',←Nat.mul_assoc B]
        exact ih h _ _ (by omega)
    contradiction

set_option maxRecDepth 64000 in
set_option maxHeartbeats 16000000 in
theorem tabla_potencias : recorrido 16384 32768 2 3=true := by decide +kernel
#print axioms tabla_potencias


theorem simetrica {D A B : Nat} (h : Distancia D A B) : Distancia D B A := by
  rcases h with h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  exact Or.inr (Or.inr h.symm)

theorem factor {D A B : Nat} (h : Distancia D A B) (C : Nat) :
    Distancia D (C*A) (C*B) := by
  unfold Distancia
  simp only [Nat.mul_assoc]
  rcases h with h|h|h
  · exact Or.inl (Nat.mul_le_mul_left _ h)
  · exact Or.inr (Or.inl (Nat.mul_le_mul_left _ h))
  exact Or.inr (Or.inr (by rw [h]))

theorem doble {A B : Nat} (h : 2*A≤B) : Distancia 32768 A B := by
  left
  apply Nat.le_trans _ (Nat.mul_le_mul_right 32768 h)
  rw [Nat.mul_comm 2 A,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by decide)

set_option exponentiation.threshold 11000 in
theorem potencias (l r : Nat) (hr : 2*r≤l+2040) :
    Distancia 32768 (2^l) (3^r) := by
  by_cases hl : 8192≤l
  · have hm : 3^(l+2048)≤4^l := by
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hl
      rw [hu,show 8192+u+2048=5*2048+u by omega,
        show 8192+u=4*2048+u by omega,Nat.pow_add 3 (5*2048),Nat.pow_add 4 (4*2048),Nat.pow_mul 3 5,Nat.pow_mul 4 4]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    apply simetrica
    apply doble
    apply Nat.le_of_not_lt
    intro he
    have hlt := Nat.pow_lt_pow_left he (by decide : 2≠0)
    rw [Nat.mul_pow,←Nat.pow_mul 3 r 2, Nat.mul_comm r 2, ←Nat.pow_mul 2 l 2, Nat.mul_comm l 2, Nat.pow_mul 2 2 l] at hlt
    have ht := Nat.le_trans (Nat.mul_le_mul_right (3^(2*r)) (by decide : 2^2≤3^2))
       (Nat.le_trans (Nat.le_of_eq (Nat.pow_add 3 2 (2*r)).symm)
       (Nat.pow_le_pow_right (by decide) (by omega : 2+2*r≤l+2048)))
    exact Nat.not_lt_of_ge (Nat.le_trans ht hm) hlt
  cases l with
  | zero =>
    cases r with
    | zero => exact Or.inr (Or.inr rfl)
    | succ r =>
      apply doble
      exact Nat.le_trans (by decide : 2*2^0≤3^1) (Nat.pow_le_pow_right (by decide) (by omega))
  | succ l =>
    cases r with
    | zero =>
      apply simetrica
      apply doble
      exact Nat.le_trans (by decide : 2*3^0≤2^1) (Nat.pow_le_pow_right (by decide) (by omega))
    | succ r =>
      rw [Nat.pow_succ',Nat.pow_succ']
      exact recorrer tabla_potencias _ _ (by omega)

#print axioms potencias


theorem con_orden {a b p q : Nat} (ha : b≤a) (hh : b+2*q≤a+2*p+2040) :
    Distancia 32768 (2^a*3^p) (2^b*3^q) := by
  by_cases hp : p≤q
  · have h := factor (potencias (a-b) (q-p) (by omega)) (2^b*3^p)
    rw [Nat.mul_right_comm (2^b) (3^p) (2^_),←Nat.pow_add,
      Nat.add_sub_of_le ha,Nat.mul_assoc (2^b) (3^p),←Nat.pow_add,Nat.add_sub_of_le hp] at h
    exact h
  apply simetrica
  apply doble
  rw [Nat.mul_left_comm]
  have ht : 2*3^q≤3^p := Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2≤3))
    (by rw [←Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) ht

theorem distancia {a b p q : Nat} (hh : b+2*q≤a+2*p+2040) (hl : a+2*p≤b+2*q+2040) :
    Distancia 32768 (2^a*3^p) (2^b*3^q) := by
  rcases Nat.le_total b a with h|h
  · exact con_orden h hh
  exact simetrica (con_orden h hl)

#print axioms distancia
end SeparacionP
