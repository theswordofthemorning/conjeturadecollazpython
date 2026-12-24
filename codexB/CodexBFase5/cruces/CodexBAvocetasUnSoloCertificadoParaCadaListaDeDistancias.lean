import CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte

/- Codex B · R1949 · Avocetas. Un lector iniciado con el intervalo entero de fases certifica distancias individuales o series completas a cualquier largo. -/
namespace CodexBAvocetasUnSoloCertificadoParaCadaListaDeDistancias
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
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre impar_siguiente par_siguiente)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (excluye cerrado ninguna)

def prueba (b j : ℕ) := excluye b 2 2 3 1 j

theorem descarte (p : prueba b j=true) : ¬Falla j := by
  rintro ⟨L,_,α,n,h,a⟩
  have z : Entre 2 2 3 (relativa α 0 n) := by
    unfold Entre relativa inversa
    rw [peso]
    norm_num
    constructor <;> linarith only [h.1,h.2.1]
  have r := ninguna h a (Nat.zero_le L) (by decide : 0<2) z b
  have v : prueba b j=false := by
    simpa [prueba,potencia,distancia,peso,iterar] using r
  rw [p] at v
  contradiction

def serie (b a : ℕ) : ℕ → Bool
  | 0 => prueba b (6*a+4)
  | k+1 => prueba b (6*(a+k+1)+4) && serie b a k

theorem completo (p : serie b a k=true) (l : a≤ i) (u : i≤a+k) : ¬Falla (6*i+4) := by
  induction k with
  | zero =>
    rw [serie] at p
    rw [show i=a by omega]
    exact descarte p
  | succ k ih =>
    rw [serie,Bool.and_eq_true] at p
    rcases le_or_gt i (a+k) with r|r
    · exact ih p.2 r
    rw [show i=a+k+1 by omega]
    exact descarte p.1

theorem cubre (p : serie b 0 k=true) : Descartadas (6*k+4) := by
  intro j l a
  have h := completo p (Nat.zero_le (j/6)) (by omega)
  rwa [show 6*(j/6)+4=j by omega] at h

end CodexBAvocetasUnSoloCertificadoParaCadaListaDeDistancias
#print axioms CodexBAvocetasUnSoloCertificadoParaCadaListaDeDistancias.descarte
#print axioms CodexBAvocetasUnSoloCertificadoParaCadaListaDeDistancias.completo
#print axioms CodexBAvocetasUnSoloCertificadoParaCadaListaDeDistancias.cubre
