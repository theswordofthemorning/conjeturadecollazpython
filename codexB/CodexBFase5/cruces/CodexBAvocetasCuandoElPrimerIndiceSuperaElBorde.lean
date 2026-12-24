import CodexBAvocetasUnaListaEntreBordesAritmeticos

/- Codex B · R1395 · Avocetas. Una sola desigualdad entre dos sucesiones bastaría para que las preguntas fueran finitas. -/
namespace CodexBAvocetasCuandoElPrimerIndiceSuperaElBorde
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina producto)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida Menor test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz corta_menor)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence no_baja copia_menor)
open CodexBAvocetasElPrimerIndiceElegido (primero marca menos creciente positivo)
open CodexBAvocetasCuantoTiempoEsperaElPrimerIndice (umbral)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa previa origen)
open CodexBAvocetasLasCopiasAltasSonLasMenores (precede)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin entera)
open CodexBAvocetasCuandoElRecordBastaParaElIntervalo (necesaria)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo transfiere pareja)
open IgualdadIdentitaria (Identicos LlegaA1 llega_a_1_iff Collatz identicos_refl)
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon mayor alcanza queda prueba baja)
open CodexBAvocetasLaVentajaDeUnRivalMasRapido (escala)
open CodexBAvocetasElCosteDePerderSinUnSocioMenor (pequeno)
open CodexBAvocetasLaZonaDondeVencerExigeSerElegida (mayor_que uniforme ventana)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (factor tope minimo valida crece)
open CodexBAvocetasUnIntervaloDeReunionesConUnMenor (borde inicial monotona cubre extiende)
open CodexBAvocetasLosVecinosDeLaFranjaDelMinimo (Pregunta Piso exige avanza escalon)
open CodexBAvocetasUnaListaEntreBordesAritmeticos (prefijo global)

theorem vacia (h : borde (d+1)<primero d) : ∀n, ¬Pregunta d n := by
  rintro n ⟨_,_,a,v⟩
  exact h.not_ge ((menos v).trans a)

theorem intervalo (h : borde (d+1)<primero D)
    (l : D≤j) (u : j≤d) : ∀n, ¬Pregunta j n := by
  apply vacia
  exact lt_of_le_of_lt (monotona (Nat.succ_le_succ u)) (h.trans_le (creciente l))

theorem finito (h : ∀d≥D,borde (d+1)<primero d) :
    Collatz ↔ Intervalo (borde D+1) := by
  rw [global,prefijo]
  refine ⟨fun t d _=>t d,?_⟩
  intro a d
  rcases lt_or_ge d D with l|l
  · exact a d l
  exact fun n v=>False.elim (vacia (h d l) n v)

end CodexBAvocetasCuandoElPrimerIndiceSuperaElBorde
#print axioms CodexBAvocetasCuandoElPrimerIndiceSuperaElBorde.vacia
#print axioms CodexBAvocetasCuandoElPrimerIndiceSuperaElBorde.intervalo
#print axioms CodexBAvocetasCuandoElPrimerIndiceSuperaElBorde.finito
