import FamiliaPar
import CentroSocio

/- Se corta el visitante justo cuando queda el número de impares fijado
   por la reserva. El sufijo así obtenido también tiene un costo en pasos. -/
namespace RelojPar
open Salidas Reinicios Cota
variable {n v u j t k L B y a W x D h : ℕ}

def sitio (a B L h z : ℕ) : Prop :=
  0 < z ∧ peso L z = peso 16 a + B + h ∧
    banda h (iterar 16 a) (iterar L z)

theorem largo (p : reserva a) (s : sitio a B L h y) :
    2^16 * 3^B ≤ 2^L := by
  obtain ⟨q,d,r⟩ := s
  by_contra! l
  have f : 2^L * 3^(peso 16 a+h) < 2^16 * 3^peso L y := by
    rw [d,show peso 16 a+B+h=B+(peso 16 a+h) by omega,pow_add (3:ℕ) B,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right l (by positivity)
  exact f.not_ge ((p _ _ _ q r).2 (mira r f))

theorem separacion (hu : 0 < iterar 16 a)
    (w : peso L u = peso 16 a+B+h)
    (b : banda h (iterar 16 a+3^(peso 16 a+B)*v) (iterar L u)) :
    ∃ z, sitio a B L h z ∧ u=z+2^L*v := by
  obtain ⟨z,q,d,r,b'⟩ := resta hu b (c:=v) (by rw [w])
  exact ⟨z,⟨q,r.symm.trans w,b'⟩,d⟩

theorem sitio_existe (ha : 0 < a) (hw : 11 ≤ peso 16 a) (p : reserva a)
    (e : x=origen a B v) (r : 2^n ∣ iterar 16 x + 1)
    (m : y < x) (q : iterar D y = iterar (16+n) x) :
    ∃ t L h z, 0 < t ∧ D=t+L+n ∧ sitio a B L h z ∧
      iterar t y=z+2^L*v ∧ h ≤ n := by
  have w := ultima ha hw p e r m q
  obtain ⟨t,k,d,f⟩ := ImparesSocio.tramo w.le
  have g := tope k (iterar t y)
  have j : 0 < t := by
    rw [d,sumaPeso,f] at w
    have := tope t y
    omega
  obtain ⟨i,c⟩ := Nat.exists_eq_add_of_le (show n ≤ k by omega)
  rw [add_comm] at c
  subst k
  rw [sumaPeso] at f
  let z := iterar i (iterar t y)
  let h := n-peso n z
  have l := tope n z
  have b : peso i (iterar t y)=peso 16 a+B+h := by
    unfold h z at *
    omega
  rw [d,sumar,sumar,sumar] at q
  obtain ⟨v',r'⟩ := r
  have g' := estrecha r' q
  rw [(salida e).1] at g'
  obtain ⟨u,s,e'⟩ := separacion (lt_trans ha (supera ha hw)) b g'
  exact ⟨t,i,h,u,j,by omega,s,e',Nat.sub_le _ _⟩

theorem caro (ha : 0 < a) (hw : 11 ≤ peso 16 a) (p : reserva a)
    (e : x=origen a B v) (r : 2^n ∣ iterar 16 x + 1)
    (m : y < x) (q : iterar D y = iterar (16+n) x) :
    ∃ L, 2^16*3^B ≤ 2^L ∧ L+n < D := by
  obtain ⟨t,i,h,z,j,d,s,_⟩ := sitio_existe ha hw p e r m q
  exact ⟨i,largo p s,by omega⟩

#print axioms largo
#print axioms sitio_existe
#print axioms caro
end RelojPar
