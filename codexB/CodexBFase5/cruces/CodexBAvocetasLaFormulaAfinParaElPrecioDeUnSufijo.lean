import CodexBAvocetasElCalendarioQueCopiaHastaElUltimoExceso

/- Codex B · R1762 · Avocetas. El coste de todo sufijo se multiplica por el inverso del prefijo. -/
namespace CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo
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

theorem partida (l : j≤ i) (h x y : ℕ) :
    inversa j (junta i h x y)=inversa j x := by rw [inversa,inicial l,inversa]

theorem escala (l : j≤h) (i x y : ℕ) :
    inversa (i+j) (junta i h x y)=inversa i x*inversa j y := by
  rw [inversa,peso_final l]
  exact CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.suma ..

theorem junta_coste (i h x y : ℕ) :
    coste (i+h) (junta i h x y)=coste i x+inversa i x*coste h y := by
  let z := junta i h x y
  have a := CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.suma (i+h) z
  have p : ∑j ∈ range i,inversa j z=∑j ∈ range i,inversa j x :=
    sum_congr rfl fun j l=>partida (mem_range.mp l).le _ _ _
  have q : ∑j ∈ range h,inversa (i+j) z=inversa i x*∑j ∈ range h,inversa j y := by
    rw [mul_sum]
    exact sum_congr rfl fun j l=>escala (mem_range.mp l).le _ _ _
  rw [sum_range_add,p,q,show inversa (i+h) z=_ from escala le_rfl i x y] at a
  change coste (i+h) z=_
  linarith only [a,CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.suma i x,
    congrArg (inversa i x*·) (CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.suma h y)]

theorem compara (c : Ras i x) (h y z : ℕ) :
    coste (i+h) (junta i h x y)-coste (i+h) (junta i h x z)=
      fase i*(coste h y-coste h z) := by
  have p : inversa i x=fase i := by rw [inversa,c _ le_rfl];rfl
  rw [junta_coste,junta_coste,p]
  ring

end CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo
#print axioms CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo.partida
#print axioms CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo.escala
#print axioms CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo.junta_coste
#print axioms CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo.compara
