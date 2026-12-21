import EjemploPar

/- Cuando un miembro baja, toda una progresión más fina también baja.
   Se conserva a la vez la exclusión de las citas tempranas. -/
namespace RelojPar
open Salidas Reinicios
set_option exponentiation.threshold 2300
variable {x d k : ℕ}

theorem bajada (m : iterar d x < x) (t : ℕ) :
    iterar d (x+2^d*t) < x+2^d*t := by
  have p : 3^peso d x < 2^d := by
    apply Nat.lt_of_mul_lt_mul_right (a:=x)
    exact lt_of_le_of_lt (BasesPadres.cota d x)
      (Nat.mul_lt_mul_of_pos_left m (by positivity))
  rw [(alzar _ _ _).1]
  exact Nat.add_lt_add_of_lt_of_le m (Nat.mul_le_mul_right t p.le)

theorem hereda (m : iterar d x < x) (p : d ≤ k) (t : ℕ) :
    iterar d (x+2^k*t) < x+2^k*t := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [pow_add,mul_assoc]
  exact bajada m _

theorem testigo (q : ℕ) :
    let x := primero+2^1257*(3^373*q)
    iterar 1257 x < x ∧
    ∀ y < x, ∀ j ≤ 389, ∀ D ≤ j+592, iterar D y ≠ iterar j x := by
  refine ⟨bajada descenso.2.1 _,?_⟩
  have u : primero+2^1257*(3^373*q)=origen 65535 373 (v0+2^373*(2^868*q)) := by
    unfold primero origen
    ring
  rw [u]
  exact concreto (2^868*q)

theorem por_padre (a v q : ℕ) (hd : d ≤ 2099)
    (h : iterar d (origen a 373 v) < origen a 373 v)
    (p : 2^373 ∣ iterar 16 (origen a 373 v)+1)
    (ha : 0 < a) (hw : 11 ≤ peso 16 a) (f : reserva a) :
    let x := origen a 373 v + 2^2099*(3^373*q)
    iterar d x < x ∧
    ∀ y < x, ∀ j ≤ 389, ∀ D ≤ j+592, iterar D y ≠ iterar j x := by
  intro X
  refine ⟨hereda h hd _,?_⟩
  intro y m j l D b z
  have u : X=origen a 373 (v+2^2083*q) := by
    unfold X origen
    ring
  have t : 2^373 ∣ iterar 16 X+1 := by
    have e : X=origen a 373 v+2^16*(2^2083*(3^373*q)) := by
      unfold X
      ring
    rw [e,(alzar _ _ _).1,add_right_comm _ _ 1]
    exact Nat.dvd_add p (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by decide : 373≤2083)) _) _)
  have := anticipado ha hw f u t (by decide +kernel : 2^607 < 2^16*3^373) m l z
  omega

#print axioms bajada
#print axioms testigo
#print axioms por_padre
end RelojPar
