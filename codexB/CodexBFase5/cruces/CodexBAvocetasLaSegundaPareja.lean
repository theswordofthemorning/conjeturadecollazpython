import CodexBAvocetasDosErroresAcotados

/- Codex B · R771 · Avocetas. Una segunda igualdad con fechas independientes fuerza igualdad de las pendientes cuando la distancia entre las entradas supera cuatro por dieciocho a la n. -/
namespace CodexBAvocetasLaSegundaPareja
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasNormalizarLaPrimeraPareja (Normal)
open CodexBAvocetasCuatroEnProgresion (punto Cuatro)
open CodexBAvocetasUnaSolaPotenciaDeDos (Razon)
open CodexBAvocetasDosErroresAcotados (error cruza)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {n k m x C p q u h a r s : ℕ}

theorem entero {A B D c E : ℤ} (b : |A|≤D) (d : |B|≤D) (t : 2*D<c)
    (e : c*E=A-B) : E=0 := by
  have f := abs_le.mp b
  have g := abs_le.mp d
  have l : 0≤c := by omega
  by_contra! h
  rcases lt_or_gt_of_ne h with z|z
  · have v := mul_le_mul_of_nonneg_left (by omega : E≤-1) l
    omega
  have v := mul_le_mul_of_nonneg_left (by omega : 1≤E) l
  omega

theorem razon (z : Normal n x C p q u h a) (l : k≤n) (v : m≤n) (t : 4*18^n<C)
    (e : iterar k (x+C*r)=iterar m (x+C*s)) :
    Razon (punto a h r) (punto a h s) := by
  have g : 2*(2*(18:ℤ)^n)<C := by
    rw [←mul_assoc]
    exact_mod_cast (show 2*2*18^n<C from t)
  refine ⟨m,k,peso k (x+C*r),peso m (x+C*s),?_⟩
  zify
  apply sub_eq_zero.mp
  apply entero (cruza z v l s) (cruza z l v r) g
  rw [error,error,e]
  ring

end CodexBAvocetasLaSegundaPareja
#print axioms CodexBAvocetasLaSegundaPareja.entero
#print axioms CodexBAvocetasLaSegundaPareja.razon
