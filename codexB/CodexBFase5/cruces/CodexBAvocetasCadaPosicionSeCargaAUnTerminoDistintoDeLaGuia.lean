import CodexBAvocetasElMayorInversoSePuedePonerAlPrincipioDelBloque

/- Codex B · R2002 · Avocetas. La suma de las inversas de cualquier bloque, incluso si queda incompleto, se acota por su máximo multiplicado por una sola suma de fases. -/
namespace CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja escala limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (diferencia)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasTreintaYDosMillonesDePasosDelRival (conjunto)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo resta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R S : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasElMayorInversoSePuedePonerAlPrincipioDelBloque (Malla despues antes enlaza)

def total (B : ℕ) := ∑i ∈ range B,fase i

def mueve (B k i : ℕ) := if k≤ i then i-k else B-(k-i)

theorem gira (a : Malla B) (b : k<B)
    (p : inversa (s+i) n≤ inversa (s+k) n) :
    inversa (s+i) n≤ inversa (s+k) n*fase (mueve B k i) := by
  unfold mueve
  split
  next l =>
    have u : s+i=s+k+(i-k) := by omega
    rw [u] at p ⊢
    exact despues p
  next l =>
    have u : s+k=s+i+(k-i) := by omega
    rw [u] at p ⊢
    exact enlaza a (by omega) (by omega) p

theorem suma_una (a : Malla B) (b : t≤B) (l : k<t)
    (p : ∀i<t,inversa (s+i) n≤ inversa (s+k) n) :
    ∑i ∈ range t,inversa (s+i) n≤ inversa (s+k) n*total B := by
  have u : (range t).image (mueve B k) ⊆ range B := by
    intro i v
    obtain ⟨r,h,rfl⟩ := mem_image.mp v
    have := mem_range.mp h
    rw [mem_range,mueve]
    split <;> omega
  have g : Set.InjOn (mueve B k) (↑(range t)) := by
    intro i v j w e
    have h := mem_range.mp v
    have z := mem_range.mp w
    unfold mueve at e
    split_ifs at e <;> omega
  calc
    _ ≤ ∑i ∈ range t,inversa (s+k) n*fase (mueve B k i) :=
      sum_le_sum fun _ h=>gira a (by omega) (p _ (mem_range.mp h))
    _ = inversa (s+k) n*∑i ∈ (range t).image (mueve B k),fase i := by rw [sum_image g,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg u fun i _ _=>le_trans (by norm_num : (0:ℚ)≤1/3) (rango i).1.le) (positiva ..).le

end CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia
#print axioms CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia.gira
#print axioms CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia.suma_una
