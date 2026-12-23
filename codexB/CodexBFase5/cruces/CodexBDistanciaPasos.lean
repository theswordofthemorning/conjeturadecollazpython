import CodexBDistanciaPotencias

/- Codex B · Distancia entre dos pasos distintos que se reducen
   al mismo 3^w. Al cancelar las potencias comunes quedan o bien
   un múltiplo estricto o una potencia de dos y otra de tres. -/
namespace CodexBDistanciaPasos
open Salidas Reinicios CodexBDistanciaPotencias CodexBMenorPaso
variable {z w m A y B d h k e : ℕ}

theorem size (d h : ℕ) : d+h<2^d*3^h := by
  have t : d+h<2^(d+h) := Nat.lt_two_pow_self
  rw [pow_add] at t
  exact t.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) h))

theorem misma (l : w≤d+h) (a : d≤e) (b : h≤k) (v : 2^d*3^h≠2^e*3^k) :
    w<3*Nat.dist (2^d*3^h) (2^e*3^k) := by
  have t := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) a)
    (Nat.pow_le_pow_right (by decide : 0<3) b)
  have s := l.trans_lt (size d h)
  have p : 2^d*3^h∣2^e*3^k := Nat.mul_dvd_mul (Nat.pow_dvd_pow _ a) (Nat.pow_dvd_pow _ b)
  have q := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne t v))
    (Nat.dvd_sub p (dvd_refl (2^d*3^h)))
  rw [Nat.dist_eq_sub_of_le t]
  omega

theorem cruza (g : Separa w) (l : w≤d+h) (r : h≤w) (a : d≤e) (b : k<h) :
    w<3*Nat.dist (2^d*3^h) (2^e*3^k) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b.le
  have t := g j (by omega) (by omega) i
  have p := size d k
  have u : d+k+j<(2^d*3^k)*(j+1) := by
    rw [mul_add,mul_one]
    have v : j≤2^d*3^k*j := Nat.le_mul_of_pos_left j (by positivity)
    omega
  rw [show 2^d*3^(k+j)=2^d*3^k*3^j by rw [pow_add,mul_assoc],
      show 2^(d+i)*3^k=2^d*3^k*2^i by rw [pow_add];ring,
      Nat.dist_mul_left,Nat.dist_comm (3^j),mul_left_comm]
  exact (lt_of_le_of_lt (by omega : w≤d+k+j) u).trans_le
    (Nat.mul_le_mul_left _ (show j+1≤3*Nat.dist (2^i) (3^j) from t))

theorem potencias (g : Separa w) (l : w≤d+h) (r : h≤w) (s : w≤e+k) (p : k≤w)
    (v : 2^d*3^h≠2^e*3^k) : w<3*Nat.dist (2^d*3^h) (2^e*3^k) := by
  rcases le_total d e with a|a
  · rcases le_or_gt h k with b|b
    · exact misma l a b v
    exact cruza g l r a b
  rw [Nat.dist_comm]
  rcases le_or_gt k h with b|b
  · exact misma s a b v.symm
  exact cruza g s p a b

theorem distancia (g : Separa w) (p : Ruta z w m A) (t : Ruta z w y B) (v : A<B) :
    w<3*(B-A) := by
  obtain ⟨d,_,a,rfl⟩ := p
  obtain ⟨e,_,b,rfl⟩ := t
  have i := CodexBTrazo.cota d m
  have j := CodexBTrazo.cota e y
  rw [←Nat.dist_eq_sub_of_le v.le]
  exact potencias g (by omega) (by omega) (by omega) (by omega) v.ne

end CodexBDistanciaPasos
#print axioms CodexBDistanciaPasos.potencias
#print axioms CodexBDistanciaPasos.distancia
