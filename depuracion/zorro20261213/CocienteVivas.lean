/- Comparación de continuaciones en pie por pesos contiguos.
   Se recorta a cero la distancia a una recta racional. -/
import FraccionEnPie
namespace RamaImpar.Fraccion
set_option maxHeartbeats 2400000

def margen (p q h w : Nat) := (p+q)*w-p*h

theorem porEncima {p q h w : Nat} (pot : 2^(p+q)≤3^p) (m : 0<margen p q h w) :
    2^h≤3^w := by
  unfold margen at m
  have s : (2^h)^(p+q) ≤ (3^w)^(p+q) := by
    rw [← Nat.pow_mul,Nat.mul_comm h,Nat.pow_mul,← Nat.pow_mul 3,Nat.mul_comm w]
    exact Nat.le_trans (Nat.pow_le_pow_left pot h) (by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_of_not_lt
  intro e
  exact Nat.not_lt_of_ge s (Nat.pow_lt_pow_left e (by intro b; rw [b,Nat.zero_mul] at m; omega))

theorem dosRamas {p q z a b c : Nat} (u : 0<z)
    (l : q*(z-p)*b ≤ p*(z+q)*a)
    (r : q*(z+q)*c ≤ p*(z+q+(p+q))*b) :
    q*z*(b+c) ≤ p*(z+(p+q))*(a+b) := by
  have v : (p+q)*z ≤ q*(z-p)+p*(z+q) := by
    have e := Nat.mul_le_mul_left q (show z≤z-p+p by omega)
    rw [Nat.mul_add] at e
    rw [Nat.add_mul,Nat.mul_add p z,Nat.mul_comm p q]
    omega
  have t : (p+q)*z*b ≤ p*(z+q)*(a+b) := by
    rw [Nat.mul_add (p*(z+q))]
    apply Nat.le_trans (Nat.mul_le_mul_right b v)
    rw [Nat.add_mul]
    exact Nat.add_le_add_right l _
  apply Nat.le_of_mul_le_mul_left _ (show 0<z+q by omega)
  calc
    (z+q)*(q*z*(b+c)) = z*(q*(z+q)*b + q*(z+q)*c) := by grind
    _ ≤ z*(q*(z+q)*b+p*(z+q+(p+q))*b) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left r _)
    _ = (z+(p+q))*((p+q)*z*b) := by grind
    _ ≤ (z+(p+q))*(p*(z+q)*(a+b)) := Nat.mul_le_mul_left _ t
    _ = (z+q)*(p*(z+(p+q))*(a+b)) := by ac_rfl

theorem cociente {p q : Nat} (pot : 2^(p+q)≤3^p) (pq : q≤p) (h w k : Nat) :
    q*margen p q h w*vivas h (w+1) k ≤ p*margen p q h (w+1)*vivas h w k := by
  induction k generalizing h w with
  | zero =>
    by_cases m : 0<margen p q h w
    · have v := porEncima pot m
      have r : 2^h≤3^(w+1) := Nat.le_trans v (Nat.pow_le_pow_right (by decide) (by omega))
      rw [vivas,vivas,if_pos v,if_pos r,Nat.mul_one,Nat.mul_one]
      exact Nat.mul_le_mul pq (by unfold margen; rw [Nat.mul_add,Nat.mul_one]; omega)
    · simp [show margen p q h w=0 by omega]
  | succ k ih =>
    by_cases m : 0<margen p q h w
    · have v := porEncima pot m
      have r : 2^h≤3^(w+1) := Nat.le_trans v (Nat.pow_le_pow_right (by decide) (by omega))
      have l := ih (h+1) w
      have u := ih (h+1) (w+1)
      have s : margen p q h (w+1)=margen p q h w+(p+q) := by
        unfold margen at *
        rw [Nat.mul_add,Nat.mul_one]
        omega
      have s1 : margen p q (h+1) w=margen p q h w-p := by
        unfold margen
        rw [Nat.mul_add,Nat.mul_one]
        omega
      have s2 : margen p q (h+1) (w+1)=margen p q h w+q := by
        unfold margen at *
        simp only [Nat.mul_add,Nat.mul_one]
        omega
      have s3 : margen p q (h+1) (w+1+1)=margen p q h w+q+(p+q) := by
        unfold margen at *
        simp only [Nat.mul_add,Nat.mul_one]
        omega
      rw [s1,s2] at l
      rw [s2,s3] at u
      simp only [s,vivas,if_pos v,if_pos r]
      exact dosRamas m l u
    · simp [show margen p q h w=0 by omega]

#print axioms cociente
end RamaImpar.Fraccion
