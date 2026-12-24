import CodexBAvocetasCuandoElPrimerIndiceSuperaElBorde

/- Codex B · R1396 · Avocetas. El menor factor entero no supera la potencia catorce de la altura positiva bajo la cota publicada de Rhin. -/
namespace CodexBAvocetasLaCotaPolinomicaDeLaRazon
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
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (factor tope minimo valida crece division)
open CodexBAvocetasUnIntervaloDeReunionesConUnMenor (borde inicial monotona cubre extiende)
open CodexBAvocetasLosVecinosDeLaFranjaDelMinimo (Pregunta Piso exige avanza escalon)
open CodexBAvocetasUnaListaEntreBordesAritmeticos (prefijo global)
open CodexBAvocetasCuandoElPrimerIndiceSuperaElBorde (vacia finito)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem tabla : tope 127=87 := by decide

theorem corta (p : 0<m) (l : m≤127) : tope m≤m^14 := by
  by_cases h : m=1
  · subst m;decide
  have g := crece l
  rw [tabla] at g
  exact g.trans ((by decide : 87≤2^14).trans (Nat.pow_le_pow_left (by omega) _))

theorem larga (h : Rhin) (l : 128≤m) :
    (m^14+1)*mayor m≤m^14*2^m := by
  have t := entera h l (queda (by omega : 0<m))
  change mayor m≤(2^m-mayor m)*m^14 at t
  rw [mul_comm _ (m^14),Nat.mul_sub] at t
  rw [add_mul,one_mul]
  have a : 0<mayor m := by unfold mayor; positivity
  omega

theorem grado (h : Rhin) (p : 0<d) : tope d≤d^14 := by
  apply (minimo ..).mpr
  apply (prueba (show 0<d^14 by positivity)).mpr
  intro m l b
  apply (division b).mp
  have v : factor m≤m^14 := by
    rcases lt_or_ge m 128 with u|u
    · exact (division b).mpr ((prueba (by positivity : 0<m^14)).mp
        ((minimo ..).mp (corta b (by omega))) m le_rfl b)
    exact (division b).mpr (larga h u)
  exact v.trans (Nat.pow_le_pow_left l _)

end CodexBAvocetasLaCotaPolinomicaDeLaRazon
#print axioms CodexBAvocetasLaCotaPolinomicaDeLaRazon.tabla
#print axioms CodexBAvocetasLaCotaPolinomicaDeLaRazon.corta
#print axioms CodexBAvocetasLaCotaPolinomicaDeLaRazon.larga
#print axioms CodexBAvocetasLaCotaPolinomicaDeLaRazon.grado
