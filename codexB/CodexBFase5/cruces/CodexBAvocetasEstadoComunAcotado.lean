import CodexBAvocetasCuandoCoincidenLasPendientes

/- Codex B · R822 · Avocetas. Con pendientes coincidentes, el estado común en el último tramo es a lo sumo 130. La cota es independiente del paso de la progresión. -/
namespace CodexBAvocetasEstadoComunAcotado
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
open CodexBAvocetasLosTresOrigenes (Origen temprana)
open CodexBAvocetasLosTresPesosDelFiltro (tramo mismo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasContraccion (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasLosDosRelojesFinales
open CodexBAvocetasCuatroEnProgresion (Cuatro)
variable {K w x p q r s t : ℕ}

open CodexBAvocetasCuandoCoincidenLasPendientes (Igual Local datos limites desfase reduce)
variable {y v m : ℕ}

open CodexBAvocetasRestosDeUnaRecta (resto cotas)
open CodexBAvocetasLaConstanteDeUnaPalabra (maximo)

theorem error {j : ℕ} (u : j≤4) (z : ℕ) : 0≤resto j z ∧ resto j z≤65 := by
  refine ⟨(cotas ..).2.2.1,?_⟩
  have h := maximo j z
  interval_cases j <;> norm_num at h <;> omega

theorem resta (l : m≤1) (h : Local y v r s m) :
    ((3:ℤ)^peso 4 (y+v*r)-2^m*3^peso (4-m) (y+v*s))*y=
    2^m*resto (4-m) (y+v*s)-resto 4 (y+v*r) := by
  have e : (3:ℤ)^peso 4 (y+v*r)*r=2^m*3^peso (4-m) (y+v*s)*s := by exact_mod_cast h.2
  have c : (2:ℤ)^m*2^(4-m)=2^4 := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
  unfold resto
  rw [h.1]
  push_cast
  linear_combination -(v:ℤ)*e - (iterar (4-m) (y+v*s):ℤ)*c

theorem distinto (g : r≠s) (h : Local y v r s m) :
    (3:ℤ)^peso 4 (y+v*r)-2^m*3^peso (4-m) (y+v*s)≠0 := by
  intro a
  have e : 3^peso 4 (y+v*r)=2^m*3^peso (4-m) (y+v*s) := by
    exact_mod_cast sub_eq_zero.mp a
  have f := h.2
  rw [←e] at f
  exact g (Nat.eq_of_mul_eq_mul_left (by positivity) f)

theorem acota (l : m≤1) (g : r≠s) (h : Local y v r s m) : y≤130 := by
  have b := resta l h
  have r₀ := error (show 4≤4 by decide) (y+v*r)
  have s₀ := error (Nat.sub_le 4 m) (y+v*s)
  have c : |(2:ℤ)^m*resto (4-m) (y+v*s)-resto 4 (y+v*r)|≤130 := by
    rw [abs_le]
    interval_cases m <;> norm_num at s₀ ⊢ <;> omega
  rw [←b,abs_mul,abs_of_nonneg (Int.natCast_nonneg y)] at c
  have d := abs_pos.mpr (distinto g h)
  have e := mul_le_mul_of_nonneg_right (show (1:ℤ)≤_ from d) (Int.natCast_nonneg y)
  rw [one_mul] at e
  exact_mod_cast e.trans c

end CodexBAvocetasEstadoComunAcotado
#print axioms CodexBAvocetasEstadoComunAcotado.error
#print axioms CodexBAvocetasEstadoComunAcotado.resta
#print axioms CodexBAvocetasEstadoComunAcotado.distinto
#print axioms CodexBAvocetasEstadoComunAcotado.acota
