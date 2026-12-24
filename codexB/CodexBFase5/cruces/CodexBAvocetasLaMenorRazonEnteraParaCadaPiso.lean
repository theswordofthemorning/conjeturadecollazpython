import CodexBAvocetasLaZonaDondeVencerExigeSerElegida

/- Codex B · R1391 · Avocetas. El mejor factor entero común se actualiza con una sola división por fecha. -/
namespace CodexBAvocetasLaMenorRazonEnteraParaCadaPiso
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

def factor (m : ℕ) := (2^m-1)/(2^m-mayor m)

def tope : ℕ → ℕ
| 0 => 1
| d+1 => max (tope d) (factor (d+1))

theorem division (p : 0<m) : factor m≤q ↔ (q+1)*mayor m≤q*2^m := by
  have b := queda p
  have a : 0<2^m-mayor m := by omega
  rw [factor,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul a,Nat.succ_eq_add_one,Nat.mul_sub,
      Nat.add_mul q 1 (2^m),one_mul]
  omega

theorem minimo (d q : ℕ) : tope d≤q ↔ Razon d q := by
  induction d with
  | zero =>
    rw [tope]
    refine ⟨fun l=>(prueba l).mpr (fun m t p=>by omega),fun h=>h.1⟩
  | succ d ih =>
    rw [tope,max_le_iff,ih,division (Nat.succ_pos d)]
    refine ⟨fun h=>(prueba h.1.1).mpr ?_,
      fun h=>⟨baja h (Nat.le_succ _),(prueba h.1).mp h _ le_rfl (Nat.succ_pos _)⟩⟩
    intro m l p
    rcases eq_or_lt_of_le l with r|r
    · subst m;exact h.2
    exact (prueba h.1.1).mp h.1 m (by omega) p

theorem valida (d : ℕ) : Razon d (tope d) := (minimo d _).mp le_rfl

theorem crece : Monotone tope :=
  fun _ _ l=>(minimo ..).mpr (baja (valida _) l)

end CodexBAvocetasLaMenorRazonEnteraParaCadaPiso
#print axioms CodexBAvocetasLaMenorRazonEnteraParaCadaPiso.division
#print axioms CodexBAvocetasLaMenorRazonEnteraParaCadaPiso.minimo
#print axioms CodexBAvocetasLaMenorRazonEnteraParaCadaPiso.valida
#print axioms CodexBAvocetasLaMenorRazonEnteraParaCadaPiso.crece
