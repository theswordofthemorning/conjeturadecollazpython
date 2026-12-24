import CodexBAvocetasCuatroEstados

/- Codex B · R666 · Avocetas. Cada valor anterior a la visita del sufijo a uno aporta un factor de al menos cuatro tercios a la distancia entre prefijos. -/
namespace CodexBAvocetasAntesDeLaVuelta
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUltimos (rama corta)
open CodexBAvocetasContraccion (positivo)
open CodexBAvocetasDosFases (uno)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {x z d j k : ℕ}

theorem plena (n : ℕ) (p : 0<n) : 4*3^n≤3*2^(2*n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤n from p)
  rw [pow_mul,pow_add,pow_add (2^2) 1 k]
  have g := Nat.pow_le_pow_left (by decide : 3≤(2:ℕ)^2) k
  omega

theorem razon (p : 0<z) (u : 0<k) (l : iterar k z=1) :
    4*3^peso k z≤3*2^k := by
  by_cases v : z=1
  · subst z
    rw [(uno k).1] at l
    rw [(uno k).2,show k%2=0 by omega,add_zero]
    have b := plena (k/2) (by omega)
    rwa [show 2*(k/2)=k by omega] at b
  have t := BasesPadres.cota k z
  rw [l,mul_one] at t
  have f := Nat.mul_le_mul_left (3^peso k z) (show 2≤z by omega)
  omega

theorem antes (a : 0<x) (t : j<d) (l : iterar d x=1) (p : ℕ) :
    3+4*3^peso d x*p ≤ 3*iterar j (rama x d p) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t.le
  rw [sumar] at l
  have u := positivo a j
  have b := razon u (by omega : 0<k) l
  rw [corta,Cota.sumaPeso,pow_add]
  have f := Nat.mul_le_mul_right (3^peso j x*p) b
  calc
    _ ≤ 3*iterar j x+(4*3^peso k (iterar j x))*(3^peso j x*p) := by
      rw [show 4*(3^peso j x*3^peso k (iterar j x))*p =
        (4*3^peso k (iterar j x))*(3^peso j x*p) by ring]
      omega
    _ ≤ _ := by
      rw [mul_add]
      exact Nat.add_le_add_left (by convert f using 1; ring) _

end CodexBAvocetasAntesDeLaVuelta
#print axioms CodexBAvocetasAntesDeLaVuelta.plena
#print axioms CodexBAvocetasAntesDeLaVuelta.razon
#print axioms CodexBAvocetasAntesDeLaVuelta.antes
