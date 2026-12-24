import CodexBAvocetasCuatroQuintosEnCadaIntervalo

/- Codex B · R917 · Avocetas. Sumar la holgura en cada unidad del mismo color da aumento proporcional a la masa ya reunida. También se trata el caso de masa cero. -/
namespace CodexBAvocetasElExcedenteSeAcumula
open Finset
open Salidas (iterar T)
open CodexBAvocetasLosPesosDelBordeExterior (paquetes digito masa hijo impar Valida todas coeficientes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso paquetes
variable {x y z n X D w a b : ℕ}

open CodexBAvocetasLasDesigualdadesDeCadaUnidad (valida maximo regresa doble impar_cota)

open CodexBAvocetasElExponenteCuatroQuintos (escala aporte extra no_neg pos quinta crece positivo holgura)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
variable {f : Fila} {r : Bool}

open CodexBAvocetasLaMasaDeUnaRespuesta (color limpia no_negativo unidad)

open CodexBAvocetasDosRamasSinDobleCuenta (borde)

open CodexBAvocetasCuatroQuintosEnCadaIntervalo (ventana pertenece alto)

noncomputable def reunida (f : Fila) (r : Bool) (X : ℕ) :=
  ∑ x∈range X, color f r x

theorem empuja (u : Respeta f) (r : Bool) (x : ℕ) :
    color f r x+color f r x/409500000≤
      color f r (2*x)+(if x%3=2 then color f r (hijo x) else 0) := by
  have z : 0≤color f r (2*x)+(if x%3=2 then color f r (hijo x) else 0) := by
    apply add_nonneg (no_negativo ..)
    split
    · exact no_negativo ..
    exact le_rfl
  by_cases h : x%3≠0 ∧ f x=r
  · obtain ⟨p,rfl⟩ := h
    refine le_trans (add_le_add le_rfl ?_) (unidad u p)
    have t := alto (by omega : 0<x) le_rfl
    rw [color,ite_eq_left rfl]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<409500000),div_mul_eq_mul_div,one_mul]
    exact t
  have a : color f r x=0 := by
    unfold color
    split
    · rename_i b
      exact limpia (by_contra fun p=>h ⟨p,b⟩)
    rfl
  rwa [a,zero_div,add_zero]

theorem mono (f : Fila) (r : Bool) {X Y : ℕ} (a : X≤Y) :
    reunida f r X≤reunida f r Y :=
  sum_le_sum_of_subset_of_nonneg (range_mono a) fun x _ _=>no_negativo f r x

theorem doble_masa (u : Respeta f) (r : Bool) (X : ℕ) :
    reunida f r X+reunida f r X/409500000≤reunida f r (2*X) := by
  have t := (sum_le_sum (s:=range X) (fun i _=>empuja u r i)).trans
    (CodexBAvocetasDosRamasSinDobleCuenta.suma X _ (no_negativo f r))
  rw [sum_add_distrib,←sum_div] at t
  exact t

theorem hay (u : Respeta f) (p : a%3≠0) (h : a<X) :
    0<reunida f (f a) (2*X) := by
  have t := lt_of_lt_of_le (one_div_pos.mpr (pos (by omega : 0<a))) (borde u p h)
  exact lt_of_lt_of_le t (sum_le_sum_of_subset_of_nonneg
    (by intro x v;exact mem_range.mpr (mem_Ico.mp v).2) (fun x _ _=>no_negativo f (f a) x))

theorem crece (u : Respeta f) (r : Bool) (X : ℕ) (p : 0<X) :
    reunida f r X*escala X≤(ventana X f r).card*(409500000:ℝ)^2 := by
  have a := doble_masa u r X
  have b := CodexBAvocetasCuatroQuintosEnCadaIntervalo.suma p f r
  rw [sum_Ico_eq_sub _ (by omega : X≤2*X)] at b
  have h : reunida f r X/409500000≤(ventana X f r).card*409500000/escala X :=
    (le_sub_iff_add_le'.mpr a).trans b
  have c := (le_div_iff₀ (pos p)).mp h
  linarith

end CodexBAvocetasElExcedenteSeAcumula
#print axioms CodexBAvocetasElExcedenteSeAcumula.empuja
#print axioms CodexBAvocetasElExcedenteSeAcumula.mono
#print axioms CodexBAvocetasElExcedenteSeAcumula.doble_masa
#print axioms CodexBAvocetasElExcedenteSeAcumula.hay
#print axioms CodexBAvocetasElExcedenteSeAcumula.crece
