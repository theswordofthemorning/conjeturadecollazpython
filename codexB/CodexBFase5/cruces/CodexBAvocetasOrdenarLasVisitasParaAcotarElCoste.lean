import CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno

/- Codex B · R1838 · Avocetas. Al multiplicar las correcciones de valores distintos no menores que x, cada valor añade a lo sumo un tercio al producto inicial x. -/
namespace CodexBAvocetasOrdenarLasVisitasParaAcotarElCoste
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (coste inversa)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z B C D E G H K L M N P Q R : ℕ}
variable {F : Finset ℕ}
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero minimo alta sube distinto no_repite bajo tres)

variable {α : ℚ}

def factor (y : ℕ) : ℚ := 1+1/(3*y:ℚ)

theorem borra (p : m∈F) (l : ∀y∈F,x≤y) (u : ∀y∈F,y≤m) :
    x+(F.erase m).card≤m := by
  have h : F.erase m ⊆ Ico x m := by
    intro j t
    obtain ⟨a,b⟩ := mem_erase.mp t
    exact mem_Ico.mpr ⟨l _ b,lt_of_le_of_ne (u _ b) a⟩
  have t := card_le_card h
  rw [Nat.card_Ico] at t
  have a := l _ p
  omega

theorem maxima (p : 0<m) (u : x+q≤m) (v : α≤x+(q:ℚ)/3) :
    α*factor m≤x+(q+1:ℚ)/3 := by
  have a : (0:ℚ)<m := by exact_mod_cast p
  have e : (x:ℚ)+q≤m := by exact_mod_cast u
  have b : (0:ℚ)≤q := by positivity
  have t : α*(1/(3*m))≤1/3 := by
    rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [factor,mul_add,mul_one]
  linarith

theorem producto (p : 0<x) (l : ∀y∈F,x≤y) :
    x*(∏y∈F,factor y)≤x+(F.card:ℚ)/3 := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|z
    · simp
    let m := F.max' z
    have a : m∈F := F.max'_mem z
    have c := ih (F.erase m) (erase_ssubset a) (fun _ t=>l _ (mem_of_mem_erase t))
    have t := maxima (p.trans_le (l _ a)) (borra a l (fun _ b=>le_max' _ _ b)) c
    rw [mul_assoc,prod_erase_mul _ _ a,
      show ((F.erase m).card:ℚ)+1=F.card by exact_mod_cast card_erase_add_one a] at t
    exact t

end CodexBAvocetasOrdenarLasVisitasParaAcotarElCoste
#print axioms CodexBAvocetasOrdenarLasVisitasParaAcotarElCoste.borra
#print axioms CodexBAvocetasOrdenarLasVisitasParaAcotarElCoste.maxima
#print axioms CodexBAvocetasOrdenarLasVisitasParaAcotarElCoste.producto
