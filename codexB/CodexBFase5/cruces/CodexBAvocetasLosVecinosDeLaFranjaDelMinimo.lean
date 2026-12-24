import CodexBAvocetasUnIntervaloDeReunionesConUnMenor

/- Codex B · R1393 · Avocetas. El escalón entre bordes aritméticos se decide por reuniones de vecinos en el árbol de récords. -/
namespace CodexBAvocetasLosVecinosDeLaFranjaDelMinimo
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

def Pregunta (d n : ℕ) :=
  1<n ∧ borde d<n ∧ n≤borde (d+1) ∧ Elegida d n

def Piso (d : ℕ) := ∀n, Pregunta d n → Identicos n (n-1)

theorem exige (h : Intervalo (borde (d+1)+1)) : Piso d := by
  rintro n ⟨p,_,a,_⟩
  exact pareja (h n (by omega) (by omega)) (h _ (by omega) (by omega))

theorem avanza (a : Intervalo (borde d+1)) (t : Piso d) :
    Intervalo (borde (d+1)+1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p b
    by_cases v : n≤borde d
    · exact a _ p (by omega)
    by_cases q : n=1
    · exact (llega_a_1_iff n).mpr (by rw [q];exact identicos_refl 1)
    by_contra e
    have h := necesaria p e (fun y l f=>ih y l f (l.trans b)) d
    have g : tope d*d<3*n := by rw [borde] at v;omega
    have x := uniforme (valida d) g h
    have r := t n ⟨by omega,by omega,by omega,x⟩
    exact e (transfiere r (ih _ (by omega) (by omega) (by omega)))

theorem escalon (d : ℕ) :
    Intervalo (borde (d+1)+1) ↔ Intervalo (borde d+1) ∧ Piso d := by
  have l := monotona (show d≤d+1 by omega)
  exact ⟨fun h=>⟨fun n p t=>h _ p (by omega),exige h⟩,fun h=>avanza h.1 h.2⟩

end CodexBAvocetasLosVecinosDeLaFranjaDelMinimo
#print axioms CodexBAvocetasLosVecinosDeLaFranjaDelMinimo.exige
#print axioms CodexBAvocetasLosVecinosDeLaFranjaDelMinimo.avanza
#print axioms CodexBAvocetasLosVecinosDeLaFranjaDelMinimo.escalon
