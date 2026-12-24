import CodexBAvocetasLaMenorRazonEnteraParaCadaPiso

/- Codex B · R1392 · Avocetas. El primer índice y las razones de las potencias acotan un intervalo completo de reuniones en plazo. -/
namespace CodexBAvocetasUnIntervaloDeReunionesConUnMenor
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

def borde (d : ℕ) := tope d*d/3

theorem inicial (d : ℕ) : d≤3*borde d+2 := by
  have b := Nat.le_mul_of_pos_left d (valida d).1
  rw [borde]
  omega

theorem monotona : Monotone borde := by
  intro j d l
  exact Nat.div_le_div_right (Nat.mul_le_mul (crece l) l)

theorem cubre (a : borde d<n) (b : n<primero d) :
    ∃k≤d, ∃x<n, iterar k x=iterar d n := by
  rw [borde] at a
  exact ventana (valida d) (by omega) b

theorem extiende (h : Intervalo (borde d+1)) : Intervalo (primero d) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p b
    by_cases a : n≤borde d
    · exact h n p (by omega)
    by_contra t
    obtain ⟨k,l,x,r,e⟩ := cubre (by omega : borde d<n) b
    have v := necesaria p t (fun y u s=>ih y u s (u.trans b)) d
    exact r.not_ge (v k l x e)

end CodexBAvocetasUnIntervaloDeReunionesConUnMenor
#print axioms CodexBAvocetasUnIntervaloDeReunionesConUnMenor.inicial
#print axioms CodexBAvocetasUnIntervaloDeReunionesConUnMenor.monotona
#print axioms CodexBAvocetasUnIntervaloDeReunionesConUnMenor.cubre
#print axioms CodexBAvocetasUnIntervaloDeReunionesConUnMenor.extiende
