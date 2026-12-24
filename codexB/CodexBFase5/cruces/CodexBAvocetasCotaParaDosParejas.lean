import CodexBAvocetasLaSegundaPareja

/- Codex B · R772 · Avocetas. Para cuatro puntos consecutivos y dos parejas, una igualdad entre las fechas n y cero fuerza un paso de la progresión a lo sumo 4 por 18^n si n es al menos tres. -/
namespace CodexBAvocetasCotaParaDosParejas
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasNormalizarLaPrimeraPareja (Normal)
open CodexBAvocetasCuatroEnProgresion (punto Cuatro)
open CodexBAvocetasUnaSolaPotenciaDeDos (Razon)
open CodexBAvocetasNormalizarLaPrimeraPareja (normal)
open CodexBAvocetasLaProgresionImposible (descarta)
open CodexBAvocetasLaSegundaPareja (razon)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {n k m x C p q u h a r s : ℕ}

theorem paridad (z : Normal n x C p q u h a) (l : 0<n) : ¬2∣h := by
  have b : ¬2∣3^u := Nat.prime_two.coprime_iff_not_dvd.mp
    (Nat.Coprime.pow_right u (by decide))
  have c : 2∣2^n := dvd_pow_self _ (by omega)
  have e := z.paso
  have f : (3:ℤ)^u=↑((3:ℕ)^u) := by norm_cast
  have g : (2:ℤ)^n=↑((2:ℕ)^n) := by norm_cast
  rw [f,g] at e
  omega

theorem tres (z : Normal n x C p q u h a) (l : 0<u) : ¬3∣h := by
  have b : ¬3∣2^n := Nat.prime_three.coprime_iff_not_dvd.mp
    (Nat.Coprime.pow_right n (by decide))
  have c : 3∣3^u := dvd_pow_self _ (by omega)
  have e := z.paso
  have f : (3:ℤ)^u=↑((3:ℕ)^u) := by norm_cast
  have g : (2:ℤ)^n=↑((2:ℕ)^n) := by norm_cast
  rw [f,g] at e
  omega

theorem dos (c : Cuatro p q r s) (b : 3≤n) (l : 0<x) (d : x<C)
    (t : iterar n (x+C*p)=x+C*q) (f : k≤n) (g : m≤n)
    (e : iterar k (x+C*r)=iterar m (x+C*s)) : C≤4*18^n := by
  by_contra! v
  have y : 3^n<C := (Nat.pow_le_pow_left (by decide : 3≤18) n).trans_lt (by omega)
  obtain ⟨h,a,z⟩ := normal (by omega) l d y t
  exact descarta c b (paridad z (by omega)) z.orden (tres z) z.primera (razon z f g v e)

end CodexBAvocetasCotaParaDosParejas
#print axioms CodexBAvocetasCotaParaDosParejas.paridad
#print axioms CodexBAvocetasCotaParaDosParejas.tres
#print axioms CodexBAvocetasCotaParaDosParejas.dos
