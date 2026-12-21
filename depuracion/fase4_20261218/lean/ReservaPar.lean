import RestarPar

/- La diferencia de pesos se conserva si se continúa una reunión. -/
namespace RelojPar
open Salidas Reinicios Cota
variable {n v u j H B y a W x D : ℕ}

def reserva (a : ℕ) : Prop := cierre a (iterar 16 a) (peso 16 a)
def origen (a B v : ℕ) := a+2^16*(3^B*v)

theorem supera (hx : 0 < x) (hw : 11 ≤ peso 16 x) : x < iterar 16 x := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^16)
  have l : 2^16 < 3^peso 16 x := lt_of_lt_of_le (by decide : 2^16 < 3^11)
    (Nat.pow_le_pow_right (by decide) hw)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right l hx) (BasesPadres.cota 16 x)

theorem salida (e : x=origen a B v) :
    iterar 16 x = iterar 16 a+3^(peso 16 a+B)*v ∧ peso 16 x = peso 16 a := by
  rw [e,origen,(alzar _ _ _).1,(alzar _ _ _).2,pow_add,mul_assoc]
  exact ⟨rfl,rfl⟩

theorem ultima (ha : 0 < a) (hw : 11 ≤ peso 16 a) (p : reserva a)
    (e : x=origen a B v) (r : 2^n ∣ iterar 16 x + 1)
    (m : y < x) (q : iterar D y = iterar (16+n) x) :
    peso 16 a+B+n < peso D y := by
  obtain ⟨f,d⟩ := salida e
  obtain ⟨b,t⟩ := r
  rw [sumar] at q
  have l : x < iterar 16 x := supera (by omega) (d.symm ▸ hw)
  obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le (ImparesSocio.mas_largo t (lt_trans m l) q).le
  rw [add_comm] at g
  subst D
  rw [sumar] at q
  rw [sumaPeso]
  have w := estrecha t q
  rw [f] at w
  have c := forzado (lt_trans ha (supera ha hw)) p
    (show y < a+2^16*(3^B*v) by rw [e,origen] at m; exact m) w
  omega

theorem antes (ha : 0 < a) (hw : 11 ≤ peso 16 a) (p : reserva a)
    (e : x=origen a B v) (r : 2^n ∣ iterar 16 x + 1)
    (m : y < x) (hj : j ≤ 16+n) (q : iterar D y = iterar j x) :
    peso j x + B < peso D y := by
  obtain ⟨k,t⟩ := Nat.exists_eq_add_of_le hj
  have w : iterar (D+k) y=iterar (16+n) x := by rw [t,sumar,sumar,q]
  have c := ultima ha hw p e r m w
  rw [sumaPeso,q] at c
  have d : peso j x+peso k (iterar j x) ≤ peso 16 a+n := by
    rw [←sumaPeso,←t,sumaPeso,(salida e).2]
    exact Nat.add_le_add_left (tope _ _) _
  omega

#print axioms ultima
#print axioms antes
end RelojPar
