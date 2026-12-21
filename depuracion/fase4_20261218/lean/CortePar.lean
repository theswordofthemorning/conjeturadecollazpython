import PuertaPar
import EtiquetasPar

/- El filtro finito se presenta como premisa. Las llegadas a M=1 con
   h positivo se eliminan por la racha impar completa. -/
namespace RelojPar
open Salidas Reinicios
variable {a B v n t L h z x y D : ℕ}
set_option exponentiation.threshold 1800

def control (a R : ℕ) (s : ℚ) :=
  ∀ L, 2^16*3^373 ≤ 2^L → L ≤ 627 →
    ∀ z, a ≤ z → abre R a 373 L s z → ∀ h, sitio a 373 L h z →
    (0 < h ∧ iterar L z+1=3^h*(iterar 16 a+1)) ∨
    (L=627 ∧ a=489583 ∧ z=semilla)

theorem inconsistente (r : 2^n ∣ x+1) (b : 0 < h) (e : z+1=3^h*(x+1))
    (q : iterar n z=iterar n x) : False := by
  obtain ⟨u,hx⟩ := r
  have d : 0 < u := by
    by_contra! a
    rw [Nat.eq_zero_of_le_zero a,mul_zero] at hx
    omega
  rw [hx,mul_left_comm] at e
  have f := ImparesSocio.racha e
  rw [q,ImparesSocio.racha hx] at f
  have g : u < 3^h*u :=
    lt_of_eq_of_lt (one_mul u).symm (Nat.mul_lt_mul_of_pos_right
      (Nat.one_lt_pow b.ne' (by decide)) d)
  exact g.ne (Nat.eq_of_mul_eq_mul_left (by positivity) f)

theorem elimina (e : x=origen a B v) (r : 2^n ∣ iterar 16 x+1)
    (d : D=t+L+n) (w : peso L z=peso 16 a+B+h) (g : iterar t y=z+2^L*v)
    (q : iterar D y=iterar (16+n) x)
    (b : 0 < h ∧ iterar L z+1=3^h*(iterar 16 a+1)) : False := by
  rw [d,sumar,sumar,sumar,g,(alzar _ _ _).1,w] at q
  apply inconsistente r b.1 _ q
  rw [add_right_comm _ _ 1,b.2,(salida e).1,pow_add 3 (peso 16 a+B) h]
  ring

theorem no_base (ha : 0 < a) (hw : 11 ≤ peso 16 a) (p : reserva a)
    (e : x=origen a B v) (r : 2^n ∣ iterar 16 x+1) (m : y<x)
    (q : iterar D y=iterar (16+n) x) : 0 < v := by
  by_contra! b
  have z : x=origen a (peso D y) 0 := by simp [e,origen,Nat.eq_zero_of_le_zero b]
  have l := ultima ha hw p z r m q
  omega

theorem extraccion {R : ℕ} {s : ℚ} {f : ℕ → ℚ}
    (ha : 3 ≤ a) (hw : 11 ≤ peso 16 a) (p : reserva a)
    (hr : 0 < R) (hp : etiqueta R a s f) (hc : control a R s)
    (e : x=origen a 373 v) (r : 2^n ∣ iterar 16 x+1) (m : y<x)
    (q : iterar D y=iterar (16+n) x) :
    ∃ t L z, D=t+L+n ∧ 627 ≤ L ∧ iterar t y=z+2^L*v ∧
      (L=627 → a=489583 ∧ z=semilla) := by
  obtain ⟨t,i,k,u,_,d,c,b,g,_,l⟩ := necesario (by omega) hw p e r m q
  have j : i ≤ 627 → i=627 ∧ a=489583 ∧ u=semilla := by
    intro h
    have u' := hc i l h u (desde p c 0 (by omega)) (ubica ha p hr hp c b) k c
    exact u'.resolve_left (elimina e r d c.2.1 g q)
  exact ⟨t,i,u,d,by by_contra! gu; exact gu.ne (j gu.le).1,g,fun k => (j k.le).2⟩

#print axioms elimina
#print axioms extraccion
end RelojPar
