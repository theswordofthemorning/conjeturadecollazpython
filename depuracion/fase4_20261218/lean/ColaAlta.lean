import TablaAlta

/-!
  Una cota cuadrática sin constantes transcendentes. Tras compensar
  por la ponderación de los dos hijos se obtiene (15/16)^k.
-/
namespace TablaAlta
variable {a b k u : ℕ}

theorem dos (x y : ℕ) : 2*(x+y)^2 ≤ 6*x^2+3*y^2 := by
  have h : (2:ℤ)*((x:ℤ)+y)^2 ≤ 6*(x:ℤ)^2+3*(y:ℤ)^2 := by
    nlinarith only [sq_nonneg (2*(x:ℤ)-y)]
  exact_mod_cast h

theorem cola (k a b : ℕ) : (altas k a b)^2*b*4^k ≤ a*15^k := by
  induction k generalizing a b with
  | zero =>
    rw [altas]
    split_ifs <;> simp
    omega
  | succ k ih =>
    rw [altas]
    split_ifs
    · simp
    let x := altas k a (2*b)
    let y := altas k (3*a) (2*b)
    calc
      _ = (2*(x+y)^2)*(2*b*4^k) := by unfold x y;rw [pow_succ];ring
      _ ≤ (6*x^2+3*y^2)*(2*b*4^k) := Nat.mul_le_mul_right _ (dos x y)
      _ = 6*(x^2*(2*b)*4^k)+3*(y^2*(2*b)*4^k) := by ring
      _ ≤ 6*(a*15^k)+3*(3*a*15^k) :=
        Nat.add_le_add (Nat.mul_le_mul_left 6 (ih a (2*b)))
          (Nat.mul_le_mul_left 3 (ih (3*a) (2*b)))
      _ = _ := by rw [pow_succ 15];ring

theorem razon (k : ℕ) : (15+k)*15^k ≤ 15*16^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc
      _ ≤ 16*((15+k)*15^k) := by
        rw [pow_succ,mul_comm (15^k) 15,←mul_assoc,←mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ 16*(15*16^k) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ];ring

theorem fraccion (hb : 0<b) (h : u^2*a*15^k≤b*16^k) :
    u*altas k a b ≤ 2^k := by
  have v : (u*altas k a b)^2 ≤ (2^k)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<b*4^k by positivity)
    calc
      _ = u^2*(altas k a b^2*b*4^k) := by ring
      _ ≤ u^2*(a*15^k) := Nat.mul_le_mul_left _ (cola k a b)
      _ ≤ b*16^k := by rw [←mul_assoc]; exact h
      _ = _ := by
        rw [←pow_mul,mul_comm k 2,pow_mul]
        change _=4^k*(b*4^k)
        rw [mul_left_comm,←mul_pow]
        rfl
  by_contra e
  have hr : 2^k < u*altas k a b := by omega
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_left hr (by decide : 2≠0)) v

theorem suficiente (hb : 0<b) (h : 15*u^2*a ≤ k) :
    u*altas k a b ≤ 2^k := by
  apply fraccion hb
  apply Nat.le_of_mul_le_mul_left _ (show 0<15 by decide)
  calc
    _ = (15*u^2*a)*15^k := by ring
    _ ≤ (15+k)*15^k := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 15*16^k := razon k
    _ ≤ 15*(b*16^k) := Nat.mul_le_mul_left _ (by
      simpa only [one_mul] using Nat.mul_le_mul_right (16^k) (show 1≤b from hb))

theorem garantia (hb : 0<b) (h : 15*u^2*a ≤ k) (r : Bool) :
    u*valor a b r*2^k ≤ 29*(u*visitas k a b r+2^k) := by
  calc
    _ = u*(valor a b r*2^k) := by ring
    _ ≤ u*(29*(visitas k a b r+altas k a b)) := Nat.mul_le_mul_left _ (carga k a b hb r)
    _ = 29*(u*visitas k a b r+u*altas k a b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (suficiente hb h) _)

#print axioms cola
#print axioms garantia
end TablaAlta
