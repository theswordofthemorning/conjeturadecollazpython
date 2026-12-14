/- Dos reuniones de longitud variable. Relojes del atajo T.
   La exclusión de visitas anteriores se demuestra en SALIDA_DOCE.md. -/
import TresUnos
namespace SalidaDoce
open Salidas TresUnos

theorem salida43 (x w z : Nat) (hw : w+1 = z)
    (hx : x+1 = 9*z) (hq : (x+1)%256 = 43) :
    iterar 8 x = iterar 8 w := by
  have he : z%256 = 147 := by omega
  have e1 : w = 146 + 2^8*(z/256) := by omega
  have e2 : x = 1322 + 2^8*(9*(z/256)) := by omega
  rw [e2, e1, trasladar, trasladar, ← Nat.mul_assoc]
  rfl

theorem salida129 (x w z : Nat) (hw : w+1 = z)
    (hx : x+1 = 27*z) (hq : (x+1)%256 = 129) :
    iterar 8 x = iterar 8 w := by
  have he : z%256 = 147 := by omega
  have e1 : w = 146 + 2^8*(z/256) := by omega
  have e2 : x = 3968 + 2^8*(27*(z/256)) := by omega
  rw [e2, e1, trasladar, trasladar, ← Nat.mul_assoc]
  rfl

theorem seis (x u : Nat) (hx : x = 786427 + 262144*u) :
    iterar 18 x + 1 = 1594319 + 531441*u := by
  rw [show x = 786427 + 2^18*u by omega, trasladar,
      show peso 18 786427 = 12 by decide, show iterar 18 786427 = 1594318 by decide]
  omega

theorem encuentro (x u a q m d : Nat) (hx : x = 786427 + 262144*u)
    (hy : 1594319 + 531441*u = 2^(a+d)*q) (hm : m+1 = 2^a*q)
    (hc : (d = 2 ∧ (3^(a+d)*q)%256 = 43) ∨ (d = 3 ∧ (3^(a+d)*q)%256 = 129)) :
    0 < m ∧ m < x ∧ iterar (18+(a+d)+8) x = iterar (a+8) m := by
  have h1 := repetir vuelta1 (a+d) (iterar 18 x) q ((seis x u hx).trans hy)
  have h2 := repetir vuelta1 a m q hm
  rw [Nat.one_mul] at h1 h2
  rw [sumar (18+(a+d)) 8, sumar 18, sumar a 8]
  rw [Nat.pow_add, Nat.mul_comm (2^a), Nat.mul_assoc] at hy
  rw [Nat.pow_add, Nat.mul_comm (3^a), Nat.mul_assoc] at h1
  rcases hc with ⟨hd,hr⟩ | ⟨hd,hr⟩
  · subst d
    rw [Nat.pow_add, Nat.mul_comm (3^a), Nat.mul_assoc] at hr
    exact ⟨by omega, by omega, salida43 _ _ _ h2 h1 (h1.symm ▸ hr)⟩
  · subst d
    rw [Nat.pow_add, Nat.mul_comm (3^a), Nat.mul_assoc] at hr
    exact ⟨by omega, by omega, salida129 _ _ _ h2 h1 (h1.symm ▸ hr)⟩

end SalidaDoce
#print axioms SalidaDoce.salida43
#print axioms SalidaDoce.salida129
#print axioms SalidaDoce.encuentro
