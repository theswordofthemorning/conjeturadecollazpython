import CodexBAvocetasLasDesigualdadesDeCadaUnidad

/- Codex B · R913 · Avocetas. El peso real es la masa entera multiplicada por 100000 y dividida por x elevado a cuatro quintos. La comparación de potencias se hace elevando a la quinta. -/
namespace CodexBAvocetasElExponenteCuatroQuintos
open Finset
open Salidas (iterar T)
open CodexBAvocetasLosPesosDelBordeExterior (paquetes digito masa hijo impar Valida todas coeficientes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso paquetes
variable {x y z n X D w a b : ℕ}

open CodexBAvocetasLasDesigualdadesDeCadaUnidad (valida maximo regresa doble impar_cota)

noncomputable def escala (x : ℕ) := (x:ℝ)^((4:ℝ)/5)
noncomputable def aporte (x : ℕ) := 100000*(masa x:ℝ)/escala x
noncomputable def extra (x : ℕ) := if x%3=2 then aporte (hijo x) else 0

theorem no_neg (x : ℕ) : 0≤escala x := Real.rpow_nonneg (by positivity) _
theorem pos (h : 0<x) : 0<escala x := Real.rpow_pos_of_pos (by positivity) _

theorem quinta (x : ℕ) : escala x^5=(x:ℝ)^4 := by
  unfold escala
  rw [←Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem crece (h : x≤y) : escala x≤escala y := by
  apply (pow_le_pow_iff_left₀ (no_neg _) (no_neg _) (by decide : 5≠0)).mp
  rw [quinta,quinta]
  exact_mod_cast Nat.pow_le_pow_left h 4

theorem positivo (x : ℕ) : 0≤aporte x := by
  unfold aporte
  exact div_nonneg (by positivity) (no_neg _)

theorem precio (a : ℕ) (p : 0<x) (v : 0<y)
    (h : a^5*y^4≤100000^5*x^4) : (a:ℝ)*masa y/escala x≤aporte y := by
  have l : (a:ℝ)*escala y≤100000*escala x := by
    have t := no_neg x
    have r := no_neg y
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5≠0)).mp
    rw [mul_pow,mul_pow,quinta,quinta]
    exact_mod_cast h
  unfold aporte
  apply (div_le_div_iff₀ (pos p) (pos v)).mpr
  calc
    _ = (a:ℝ)*escala y*masa y := by ring
    _ ≤ 100000*escala x*masa y := mul_le_mul_of_nonneg_right l (by positivity)
    _ = _ := by ring

theorem holgura (h : x%3≠0) :
    aporte x+1/escala x≤aporte (2*x)+extra x := by
  have p : 0<x := by omega
  have r : (100000:ℝ)*masa x+1≤57434*masa (2*x)+138316*impar x := by
    exact_mod_cast (valida x).2 h
  have t := div_le_div_of_nonneg_right r (no_neg x)
  unfold aporte at *
  rw [add_div,add_div] at t
  refine t.trans (add_le_add ?_ ?_)
  · simpa [aporte] using precio 57434 p (by omega : 0<2*x) (doble x)
  unfold impar extra
  split
  · rename_i a
    simpa [aporte] using precio 138316 p (regresa a).1 (impar_cota x)
  simp

end CodexBAvocetasElExponenteCuatroQuintos
#print axioms CodexBAvocetasElExponenteCuatroQuintos.no_neg
#print axioms CodexBAvocetasElExponenteCuatroQuintos.pos
#print axioms CodexBAvocetasElExponenteCuatroQuintos.quinta
#print axioms CodexBAvocetasElExponenteCuatroQuintos.crece
#print axioms CodexBAvocetasElExponenteCuatroQuintos.positivo
#print axioms CodexBAvocetasElExponenteCuatroQuintos.precio
#print axioms CodexBAvocetasElExponenteCuatroQuintos.holgura
