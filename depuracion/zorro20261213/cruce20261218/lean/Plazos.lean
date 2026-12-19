import Subfamilias

/-!
  Casillas completas de Ratón. Los porcentajes se refieren al módulo nuevo.
  El mínimo no trivial de una clase necesariamente conserva su casilla.
-/
namespace Letras
open Finset
open scoped Classical

def Supera (n k : ℕ) : Prop :=
  (k-1)*moduloTotal n < k * #((range (moduloTotal n)).filter (Resuelta n))

theorem grado {n k : ℕ} (h : k*(resultado n-1)<moduloTotal n) (hk : 0<k) :
    Supera n k := by
  rw [← cuenta_abiertas, Nat.add_sub_cancel_left] at h
  have a := Nat.mul_le_mul_left k (completas n)
  rw [Nat.mul_add] at a
  rw [Supera, Nat.sub_mul,one_mul]
  have hm : moduloTotal n ≤ k * moduloTotal n := by
    simpa only [one_mul] using Nat.mul_le_mul_right (moduloTotal n) (show 1≤k from hk)
  omega

set_option maxRecDepth 4000
set_option maxHeartbeats 6000000

theorem resto51 : #(abiertas 35) = 19655659093360 := by
  have h : resultado 35 = 19655659093361 := by decide +kernel
  have := cuenta_abiertas 35
  omega

theorem resto18 : #(abiertas 2) = 23520 := by
  have h : resultado 2 = 23521 := by decide +kernel
  have := cuenta_abiertas 2
  omega

theorem global18 : Supera 2 100 := grado (by decide +kernel) (by decide)
theorem global51 : Supera 35 1000 := grado (by decide +kernel) (by decide)
theorem global95 : Supera 79 10000 := grado (by decide +kernel) (by decide)
theorem global146 : Supera 130 100000 := grado (by decide +kernel) (by decide)
theorem global200 : Supera 184 1000000 := grado (by decide +kernel) (by decide)

#print axioms resto18
#print axioms global18
#print axioms resto51
#print axioms global51
#print axioms global95
#print axioms global146
#print axioms global200
end Letras
