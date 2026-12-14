/- El cociente varía en una progresión cuando se prolonga una
   misma palabra de paridades. No se supone que la órbita sea inyectiva. -/
import CocienteUnion
namespace Camaleonas.Uniones
open Salidas TresUnos PasoGiro
variable {a h r n t x y s : ℕ} {k : ℤ}

theorem prefijo (ht : t≤n) (x s : ℕ) :
    iterar t (x+2^n*s)=iterar t x+3^peso t x*(2^(n-t)*s) := by
  rw [show 2^n*s=2^t*(2^(n-t)*s) by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le ht]]
  exact TresUnos.trasladar t x _

theorem misma_palabra (n x s : ℕ) : Mismas n x (x+2^n*s) := by
  intro t ht
  rw [prefijo ht.le,show n-t=(n-t-1)+1 by omega,pow_succ',mul_assoc,mul_left_comm]
  omega

theorem caracterizacion (hp : Mismas n x y) (hu : x≤y) :
    ∃ s : ℕ, y=x+2^n*s := by
  obtain ⟨v,hv,_⟩ := cociente hp
  have hh : 0≤v := by
    by_contra! he
    have := mul_neg_of_pos_of_neg (by positivity : (0:ℤ)<2^n) he
    omega
  refine ⟨v.toNat,?_⟩
  have ht : (y:ℤ)=x+↑(2^n*v.toNat:ℕ) := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.toNat_of_nonneg hh]; omega
  exact_mod_cast ht

def Cociente (a h r x : ℕ) (k : ℤ) :=
  (iterar (a+h) x:ℤ)-iterar a x=2^r*k

theorem progresion (hk : Cociente a h r x k) (s : ℕ) :
    Cociente a h r (x+2^(a+h+r)*s)
      (k+3^peso a x*pendiente h (iterar a x)*s) := by
  unfold Cociente at hk ⊢
  rw [prefijo (show a+h≤a+h+r by omega),prefijo (show a≤a+h+r by omega),
    show a+h+r-(a+h)=r by omega,show a+h+r-a=h+r by omega,producto_pesos]
  unfold pendiente
  push_cast
  rw [pow_add,pow_add]
  linear_combination hk

theorem pasado (hk : Cociente a h r x k) :
    (2:ℤ)^(a+h+r)*k =
      3^peso a x * pendiente h (iterar a x)*x+
      pendiente h (iterar a x)*aditivo a x+2^a*aditivo h (iterar a x) := by
  unfold Cociente at hk
  rw [sumar] at hk
  unfold aditivo pendiente
  rw [pow_add,pow_add]
  linear_combination -((2:ℤ)^a*2^h)*hk

#print axioms misma_palabra
#print axioms caracterizacion
#print axioms progresion
#print axioms pasado
end Camaleonas.Uniones
