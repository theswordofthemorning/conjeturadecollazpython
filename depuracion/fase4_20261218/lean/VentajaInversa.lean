import PrecioInverso

/- Si las ventajas relativas son pequeñas a partir de una fecha,
   se controla cualquier grupo finito de pasos posteriores. -/
namespace VentajaInversa
open Salidas Reinicios Cota PrecioCamino PrecioInverso CitasProporcionales
variable {d x y l i j q : ℕ}

def Cierre := ∀ q, 0<q → ∃ d, Bueno d q

theorem crece (d l y : ℕ) : minimo (d+l) y ≤ 2^l*minimo d y := by
  induction l with
  | zero => simp
  | succ l ih =>
    apply le_trans (doble _ _)
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ ih

theorem varios (h : Bueno d q) (hy : 3≤y) (l : ℕ) :
    q*2^l*minimo d y ≤ q*minimo (d+l) y + l*2^l*minimo d y := by
  induction l with
  | zero => simp
  | succ l ih =>
    have g := despues h (show d≤d+l by omega) y hy
    have a := crece d (l+1) y
    rw [pow_succ,←add_assoc d l 1] at a ⊢
    linarith only [g,a,ih]

theorem vuelta (hl : 0<l) (hy : 3≤y) (e : iterar l y=y) :
    3^peso l y < 2^l := by
  have u : 0 < peso l y := by
    by_contra! z
    have a := todo_par (show peso l y=0 by omega)
    rw [e] at a
    have b := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_two_pow (by omega : l≠0))
      (show 0<y by omega)
    omega
  have v := estricto u
  rw [e] at v
  exact Nat.lt_of_mul_lt_mul_right v

theorem sin_ciclo (c : Cierre) (hl : 0<l) (hy : 3≤y) (e : iterar l y=y) : False := by
  let q := l*2^l+1
  obtain ⟨d,h⟩ := c q (by unfold q;omega)
  have u := varios h hy l
  have v := prolongar d l y
  rw [e] at v
  have p := positivo d (show 0<y by omega)
  have g : q*2^l ≤ q*3^peso l y+l*2^l := by
    apply Nat.le_of_mul_le_mul_right _ p
    linarith only [u,Nat.mul_le_mul_left q v]
  have z := Nat.mul_le_mul_left q (show 3^peso l y+1≤2^l from vuelta hl hy e)
  rw [mul_add,mul_one] at z
  have a : l*2^l<q := by unfold q;omega
  omega

theorem inyectiva (c : Cierre) (u : ∀ i, 3 ≤ iterar i x) :
    Function.Injective (fun i => iterar i x) := by
  have h (a b : ℕ) (e : iterar a x=iterar b x) (v : a<b) : False := by
    apply sin_ciclo c (show 0<b-a by omega) (u a)
    rw [←Salidas.sumar,show a+(b-a)=b by omega,e]
  intro i j e
  rcases lt_trichotomy i j with v|v|v
  · exact False.elim (h i j e v)
  · exact v
  · exact False.elim (h j i e.symm v)

theorem primer_impar (hx : x%2=1) (u : 0<l) :
    (3*x+1)*minimo l (iterar l x) ≤ 3*x*2^l*iterar l x := by
  cases l with
  | zero => omega
  | succ l =>
    apply le_trans (Nat.mul_le_mul_left _ (menor _ _))
    rw [←PrecioCamino.impar l x hx,pow_succ,iterar]
    have h : bruto l (T x) ≤ 2^l*iterar l (T x) := BasesPadres.cota _ _
    linarith only [Nat.mul_le_mul_left (2*(3*x)) h]

theorem contraste {a b r z s k : ℕ} (hs : 0<s) (hz : 0<z) (hk : 0<k)
    (u : (2*r)*z ≤ (2*r)*a+z) (v : r*b+ k*z ≤ r*k*z) (w : a≤z)
    (g : (4*r*s)*k*a ≤ (4*r*s)*b+s*k*a) : False := by
  have h := Nat.mul_le_mul_left (2*s*k) u
  have p := Nat.mul_le_mul_left (4*s) v
  have e := Nat.mul_le_mul_left (s*k) w
  have t : 0<s*k*z := by positivity
  linarith only [h,p,e,t,g]

theorem fuerza (hx : x%2=1) (hl : 0<l)
    (e : iterar (d+l) x=y) (hy : 3≤y)
    (h : Bueno d (4*(3*x+1)*l))
    (u : (2*(3*x+1))*2^d*y ≤ (2*(3*x+1))*minimo d y + 2^d*y) : False := by
  have z : 0<2^d*y := by
    have t : 0<y := by omega
    positivity
  have v := primer_impar hx (show 0<d+l by omega)
  rw [e,pow_add] at v
  apply contraste (r:=3*x+1) (a:=minimo d y) (b:=minimo (d+l) y)
      hl z (show 0<2^l by positivity) _ _ (arriba d y) (varios h hy l)
  · rw [←mul_assoc]
    exact u
  · linarith only [v]

end VentajaInversa
#print axioms VentajaInversa.varios
#print axioms VentajaInversa.sin_ciclo
#print axioms VentajaInversa.fuerza
