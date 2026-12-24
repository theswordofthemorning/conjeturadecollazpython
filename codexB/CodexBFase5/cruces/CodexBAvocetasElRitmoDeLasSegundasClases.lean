import CodexBAvocetasUnaSolaSegundaClaseEnCadaPausa

/- Codex B · R1633 · Avocetas. La cuenta de pausas es el largo menos el peso mínimo. De una segunda clase a la siguiente transcurren dos o tres pasos. -/
namespace CodexBAvocetasElRitmoDeLasSegundasClases
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)
open CodexBAvocetasLasDosDistanciasAlMayorInverso (arriba abajo posterior anterior)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial conjunto)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasSepararDosPalabrasDeParidades (cancela)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo Ras piso limite siguiente una existe)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina final_impar final_cualquiera domina_coste)
open CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo (pesos unico clase traslada)
open CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo (defectos abajo_min un_tercio resta total)
open CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo (balance precio lejos)
open CodexBAvocetasUnaSeparacionFijaEntreElMaximoYLosDemas (hasta separacion)
open CodexBAvocetasElCosteDeLasCuatroTerminaciones (mismo par impar dos_pares par_impar impar_par dos_impares)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa Segunda intervalo bit ultimo)
open CodexBAvocetasLosDosRestosDeLaParteSuperior (Cerca cerca forma brecha previa_segunda caracterizacion)

instance (j : ℕ) : Decidable (Pausa j) := inferInstanceAs (Decidable (minimo (j+1)=minimo j))

def pausas (H : ℕ) := (range H).filter Pausa

theorem uno (t : ¬Pausa j) : minimo (j+1)=minimo j+1 := by
  obtain ⟨p,q⟩ := siguiente j
  unfold Pausa at t
  omega

theorem cantidad (H : ℕ) : (pausas H).card+minimo H=H := by
  induction H with
  | zero => decide +kernel
  | succ H ih =>
    have t : H∉pausas H := fun h=>(lt_irrefl H) (mem_range.mp (mem_filter.mp h).1)
    by_cases l : Pausa H
    · have z : pausas (H+1)=insert H (pausas H) := by
        simp [pausas,range_add_one,filter_insert,l]
      rw [z,card_insert_of_notMem t,l]
      omega
    have z : pausas (H+1)=pausas H := by
      simp [pausas,range_add_one,filter_insert,l]
    rw [z,uno l]
    omega

theorem separadas (j : ℕ) : minimo j<minimo (j+2) := by
  have p := piso (j+2)
  by_contra! v
  have h := (p.trans (Nat.pow_le_pow_right (by decide) v)).trans_lt (CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco.estricto j)
  rw [pow_add] at h
  omega

theorem tres (j : ℕ) : minimo (j+3)≤minimo j+2 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul (piso j) (by decide)

theorem no_juntas (t : Pausa j) : ¬Pausa (j+1) := by
  intro g
  exact (separadas j).ne (g.trans t).symm

theorem aparece (j : ℕ) : Pausa j ∨ Pausa (j+1) ∨ Pausa (j+2) := by
  by_contra! h
  have g := tres j
  rw [uno h.2.2,uno h.2.1,uno h.1] at g
  omega

theorem retorno (t : Pausa j) :
    ¬Pausa (j+1) ∧ (Pausa (j+2) ∨ (¬Pausa (j+2) ∧ Pausa (j+3))) := by
  refine ⟨no_juntas t,?_⟩
  exact or_iff_not_imp_left.mpr fun h=>⟨h,((aparece (j+1)).resolve_left (no_juntas t)).resolve_left h⟩

end CodexBAvocetasElRitmoDeLasSegundasClases
#print axioms CodexBAvocetasElRitmoDeLasSegundasClases.uno
#print axioms CodexBAvocetasElRitmoDeLasSegundasClases.cantidad
#print axioms CodexBAvocetasElRitmoDeLasSegundasClases.separadas
#print axioms CodexBAvocetasElRitmoDeLasSegundasClases.tres
#print axioms CodexBAvocetasElRitmoDeLasSegundasClases.no_juntas
#print axioms CodexBAvocetasElRitmoDeLasSegundasClases.aparece
#print axioms CodexBAvocetasElRitmoDeLasSegundasClases.retorno
