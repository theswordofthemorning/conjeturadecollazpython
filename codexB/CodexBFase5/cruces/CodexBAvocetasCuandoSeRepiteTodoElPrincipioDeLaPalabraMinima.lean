import CodexBAvocetasElGradoExactoDeCadaFranjaDePerdidaFija

/- Codex B · R1729 · Avocetas. Un tramo copia el principio de la guía si y solo si su fase inicial es la mayor de todo el tramo. -/
namespace CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima
open CodexBAvocetasDosFraccionesConsecutivas (Par paso)
open CodexBAvocetasUnCertificadoCortoParaCadaAltura (Cubre existe)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor inverso positiva multiplica rango suma)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (cambia llega diferente)
open CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos (producto primera segunda)
open CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo (Ajuste)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho)
open CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos (adelante)
open CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos (Regreso espera regla)
open CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados (Repite)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo)
open CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque (por_debajo exacto)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}

def Copia (d i : ℕ) := ∀j≤d,minimo (i+j)=minimo i+minimo j

theorem subaditivo (i j : ℕ) : minimo (i+j)≤minimo i+minimo j := by
  rw [minimo_le,pow_add,pow_add]
  exact Nat.mul_le_mul (piso i) (piso j)

theorem sin_aumento (i j : ℕ) :
    minimo (i+j)=minimo i+minimo j ↔ fase (i+j)≤fase i := by
  have t := monotono (show i≤ i+j by omega)
  have v := subaditivo i j
  have p : 0<fase i := lt_trans (by norm_num : (0:ℚ)<1/3) (rango i).1
  have e : fase i*factor j (minimo (i+j)-minimo i)≤fase i ↔
      factor j (minimo (i+j)-minimo i)≤1 := by
    constructor
    · intro l
      exact le_of_mul_le_mul_left (by rwa [mul_one]) p
    intro l
    exact mul_le_of_le_one_right p.le l
  rw [cambia,e,factor,div_le_iff₀ (by positivity),one_mul]
  have q : minimo j≤minimo (i+j)-minimo i ↔
      (2:ℚ)^j≤3^(minimo (i+j)-minimo i) := by
    rw [minimo_le]
    norm_cast
  rw [←q]
  omega

theorem criterio (d i : ℕ) : Copia d i ↔ ∀j≤d,fase (i+j)≤fase i := by
  simp only [Copia,sin_aumento]

end CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima
#print axioms CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima.subaditivo
#print axioms CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima.sin_aumento
#print axioms CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima.criterio
