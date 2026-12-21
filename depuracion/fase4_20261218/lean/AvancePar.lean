import CortePar

/- Comparación entera de la altura al entrar en un centro con la
   alcanzable en cierto número de pasos desde un socio menor. -/
namespace RelojPar
open Salidas Reinicios Cota
variable {L v t a y z : ℕ}
set_option exponentiation.threshold 1800

def techo : ℕ := 3000000+2^16*3^373

theorem tope_y (ha : a ≤ 3000000) (hv : 0 < v) (m : y < origen a 373 v) :
    y+1 ≤ techo*v := by
  unfold techo
  rw [add_mul,mul_assoc]
  exact le_trans m (Nat.add_le_add_right (ha.trans (Nat.le_mul_of_pos_right _ hv)) _)

theorem altura_de_centro {m : ℕ} (l : m ≤ L) (q : iterar t y=z+2^L*v) :
    2^m*v ≤ iterar t y+1 := by
  rw [q]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)) (by omega)

theorem plazo_de_centro {m b : ℕ} (d : 3^b*techo < 2^b*2^m) (p : y+1 ≤ techo*v) (hv : 0 < v)
    (q : 2^m*v ≤ iterar t y+1) : b+1 ≤ t := by
  by_contra! l
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show t ≤ b from by omega)
  have h := ImparesSocio.altos t y
  have f := Nat.pow_le_pow_right (by decide : 0<3) (tope t y)
  have e : 2^t*(iterar t y+1) ≤ 3^t*(y+1) := by
    rw [mul_add,mul_one]
    exact le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_right _ f) _)
  apply (Nat.mul_lt_mul_of_pos_right d hv).not_ge
  calc
    _ = 2^b*(2^m*v) := mul_assoc _ _ _
    _ ≤ 2^b*(iterar t y+1) := Nat.mul_le_mul_left _ q
    _ = 2^k*(2^t*(iterar t y+1)) := by rw [←mul_assoc,←pow_add,add_comm k,← hk]
    _ ≤ 3^k*(3^t*(y+1)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) e
    _ = 3^b*(y+1) := by rw [←mul_assoc,←pow_add,add_comm k,← hk]
    _ ≤ 3^b*techo*v := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ p

theorem peso_de_centro {m b : ℕ} (d : 3^b*techo+3^(b+1) < 2^(b+1)*2^m) (p : y+1 ≤ techo*v) (hv : 0 < v)
    (q : 2^m*v ≤ iterar (b+1) y+1) : peso (b+1) y=(b+1) := by
  have l := tope (b+1) y
  by_contra! g
  have f := Nat.pow_le_pow_right (by decide : 0<3) (show peso (b+1) y ≤ b by omega)
  apply (Nat.mul_lt_mul_of_pos_right
    d hv).not_ge
  calc
    _ = 2^(b+1)*(2^m*v) := mul_assoc _ _ _
    _ ≤ 2^(b+1)*(iterar (b+1) y+1) := Nat.mul_le_mul_left _ q
    _ ≤ 3^peso (b+1) y*y+3^(b+1) := ImparesSocio.altos _ _
    _ ≤ 3^b*(techo*v)+3^(b+1)*v := Nat.add_le_add (Nat.mul_le_mul f (by omega))
      (Nat.le_mul_of_pos_right _ hv)
    _ = _ := by rw [add_mul,mul_assoc]

theorem base_grande (l : 627 ≤ L) (q : iterar t y=z+2^L*v) :
    2^627*v ≤ iterar t y+1 := altura_de_centro l q

theorem arranque (p : y+1 ≤ techo*v) (hv : 0 < v)
    (q : 2^627*v ≤ iterar t y+1) : 34 ≤ t :=
  plazo_de_centro (b:=33) (by decide +kernel) p hv q

theorem treinta_y_cuatro (p : y+1 ≤ techo*v) (hv : 0 < v)
    (q : 2^627*v ≤ iterar 34 y+1) : peso 34 y=34 :=
  peso_de_centro (b:=33) (by decide +kernel) p hv q

theorem solo_unos (p : peso t y=t) : 2^t*(iterar t y+1)=3^t*(y+1) := by
  induction t generalizing y with
  | zero => simp [iterar]
  | succ t ih =>
    rw [peso] at p
    have h := tope t (T y)
    have q : 2*(T y+1)=3*(y+1) := by
      unfold T
      split <;> omega
    rw [iterar,pow_succ',mul_assoc,ih (by omega),pow_succ]
    rw [mul_left_comm,q,mul_assoc]

#print axioms arranque
#print axioms treinta_y_cuatro
#print axioms solo_unos
end RelojPar
