import CodexBAvocetasLosVecinosDeLaFranjaDelMinimo

/- Codex B · R1394 · Avocetas. La reunión de los vecinos seleccionados es equivalente a Collatz sin ninguna premisa externa. -/
namespace CodexBAvocetasUnaListaEntreBordesAritmeticos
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

theorem prefijo (d : ℕ) : Intervalo (borde d+1) ↔ ∀j<d, Piso j := by
  induction d with
  | zero =>
    rw [show borde 0=0 by decide]
    exact ⟨fun _ j l=>by omega,fun _ n p b=>by omega⟩
  | succ d ih =>
    rw [escalon,ih]
    refine ⟨?_,fun h=>⟨fun j l=>h j (by omega),h d (by omega)⟩⟩
    rintro ⟨a,b⟩ j l
    rcases eq_or_lt_of_le (show j≤d by omega) with h|h
    · exact h ▸ b
    exact a j h

theorem global : Collatz ↔ ∀d,Piso d := by
  constructor
  · exact fun h d=>exige (fun n p _=>h n p)
  intro h n p
  have a := inicial (3*n)
  exact (prefijo (3*n)).mpr (fun d _=>h d) n p (by omega)

theorem unica (h : Pregunta j n) (a : Pregunta d n) : j=d := by
  have b := h.2.1
  have c := h.2.2.1
  have t := a.2.1
  have v := a.2.2.1
  rcases lt_trichotomy j d with l|l|l
  · exact False.elim (t.not_ge (c.trans (monotona l)))
  · exact l
  exact False.elim (b.not_ge (v.trans (monotona l)))

end CodexBAvocetasUnaListaEntreBordesAritmeticos
#print axioms CodexBAvocetasUnaListaEntreBordesAritmeticos.prefijo
#print axioms CodexBAvocetasUnaListaEntreBordesAritmeticos.global
#print axioms CodexBAvocetasUnaListaEntreBordesAritmeticos.unica
