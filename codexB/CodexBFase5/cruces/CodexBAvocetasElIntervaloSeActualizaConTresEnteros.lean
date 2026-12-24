import CodexBAvocetasLaTransicionEnteraDeLasDosVisitas

/- Codex B · R1947 · Avocetas. Se conserva un intervalo semiabierto que contiene la fase normalizada. Los dos hijos se obtienen con un denominador común y sin operaciones de coma flotante. -/
namespace CodexBAvocetasElIntervaloSeActualizaConTresEnteros
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia cubierto)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa visita avanza rango lee)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia grande descompone escala pesos bit)
open CodexBAvocetasLaTransicionEnteraDeLasDosVisitas (paso doble siguiente cuenta)

def Entre (p l u : ℕ) (β : ℚ) := (l:ℚ)≤p*β ∧ (p:ℚ)*β<u

theorem impar_siguiente (positivo : 0<p) (h : Franja α L n) (v : i<L)
    (b : Entre p l u (relativa α i n)) (a : iterar i n%2=1) :
    l<2*p ∧ Entre (2*p) (3*l) (3*min u (2*p)) (relativa α (i+1) n) := by
  have r := (lee h v).mp a
  have e := avanza α i n
  rw [a,pow_one] at e
  have t : 0<(p:ℚ) := by exact_mod_cast positivo
  have g := mul_lt_mul_of_pos_left r t
  have z := congrArg (fun x : ℚ=>(p:ℚ)*x) e
  have y : (l:ℚ)<2*p := by linarith only [b.1,g]
  refine ⟨by exact_mod_cast y,?_⟩
  unfold Entre
  push_cast
  constructor
  · linarith only [b.1,z]
  rcases le_total (u:ℚ) (2*p) with t|t
  · rw [min_eq_left t]
    linarith only [b.2,z]
  rw [min_eq_right t]
  linarith only [g,z]

theorem par_siguiente (h : Franja α L n) (v : i<L)
    (b : Entre p l u (relativa α i n)) (a : iterar i n%2=0) :
    2*p<u ∧ Entre (2*p) (max l (2*p)) u (relativa α (i+1) n) := by
  have r : 2≤relativa α i n := le_of_not_gt fun t=>by have := (lee h v).mpr t;omega
  have e := avanza α i n
  rw [a,pow_zero] at e
  have g := mul_le_mul_of_nonneg_left r (show (0:ℚ)≤p by positivity)
  have z := congrArg (fun x : ℚ=>(p:ℚ)*x) e
  have y : (2:ℚ)*p<u := by linarith only [b.2,g]
  refine ⟨by exact_mod_cast y,?_⟩
  unfold Entre
  push_cast
  exact ⟨max_le (by linarith only [b.1,z]) (by linarith only [g,z]),by linarith only [b.2,z]⟩

end CodexBAvocetasElIntervaloSeActualizaConTresEnteros
#print axioms CodexBAvocetasElIntervaloSeActualizaConTresEnteros.impar_siguiente
#print axioms CodexBAvocetasElIntervaloSeActualizaConTresEnteros.par_siguiente
