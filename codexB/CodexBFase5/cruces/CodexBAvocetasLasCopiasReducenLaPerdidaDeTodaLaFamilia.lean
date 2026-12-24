import CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo

/- Codex B · R1763 · Avocetas. Un inicio común preserva todos los excesos y ajusta todas las diferencias. -/
namespace CodexBAvocetasLasCopiasReducenLaPerdidaDeTodaLaFamilia
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial ultimo conjunto vuelve)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras existe)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina_coste)
open CodexBAvocetasLaPerdidaExactaDeUnCambio (diferencia todas)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (diferente)
open CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima (Copia subaditivo)
open CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior (Salto hay_salto)
open CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto (encuentra plazo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra (peso_final paridad distintos primera restaura)
open CodexBAvocetasElCalendarioQueCopiaHastaElUltimoExceso (firme sigue copia_iff mismo_exceso maxima)
open CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo (partida escala junta_coste compara)

theorem margen (w : Ras i x) (c : Copia d i) (u : Extrema d z) (y : ℕ) :
    Extrema (i+d) (junta i (d+1) x z) ∧
    coste (i+d+1) (junta i (d+1) x z)-coste (i+d+1) (junta i (d+1) x y)=
      fase i*(coste (d+1) z-coste (d+1) y) := by
  exact ⟨(maxima w u).mpr c,by rw [add_assoc];exact compara w _ _ _⟩

theorem menor (p : 0< i) : fase i<1 := by
  refine lt_of_le_of_ne (rango i).2 ?_
  have t := diferente p 0
  rw [zero_add,show fase 0=1 by simp [fase,factor,minimo]] at t
  exact t

theorem acorta (w : Ras i x) (c : Copia d i) (u : Extrema d z)
    (p : 0< i) (s : coste (d+1) y<coste (d+1) z) :
    coste (i+d+1) (junta i (d+1) x z)-coste (i+d+1) (junta i (d+1) x y)<
      coste (d+1) z-coste (d+1) y := by
  rw [(margen w c u y).2]
  exact mul_lt_of_lt_one_left (sub_pos.mpr s) (menor p)

theorem total_copia (w : Ras i x) (c : Copia d i) (u : Extrema d z)
    (v : Previa (d+1) y) (b : coste (d+1) z-coste (d+1) y≤ω) :
    Previa (i+d+1) (junta i (d+1) x y) ∧
    coste (i+d+1) (junta i (d+1) x z)-coste (i+d+1) (junta i (d+1) x y)≤ω := by
  refine ⟨firme v w,?_⟩
  rw [(margen w c u y).2]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (domina_coste u v)) (rango i).2).trans b

end CodexBAvocetasLasCopiasReducenLaPerdidaDeTodaLaFamilia
#print axioms CodexBAvocetasLasCopiasReducenLaPerdidaDeTodaLaFamilia.margen
#print axioms CodexBAvocetasLasCopiasReducenLaPerdidaDeTodaLaFamilia.menor
#print axioms CodexBAvocetasLasCopiasReducenLaPerdidaDeTodaLaFamilia.acorta
#print axioms CodexBAvocetasLasCopiasReducenLaPerdidaDeTodaLaFamilia.total_copia
