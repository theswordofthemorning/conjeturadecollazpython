import CodexBAvocetasUnLectorDeSufijosQueExcluyeDistanciasSinTope

/- Codex B · R1987 · Avocetas. Un lector inverso finito que termina resuelve todas las fases, todas las distancias y todos los largos bajo un límite de exceso de impares. -/
namespace CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia cubierto)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (Rota distintas)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa rango avanza)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia descompone pesos)
open CodexBAvocetasLaTransicionEnteraDeLasDosVisitas (siguiente)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (cerrado)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro (Techo antes limita baja)
open CodexBAvocetasUnSoloCorteParaRetrocederEnLaFaseNormalizada (PasoFase retrocede)
open CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion (Estado Responde raiz fin inicio previo regresa)
open CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal (pasa valida)
open CodexBAvocetasUnLectorDeSufijosQueExcluyeDistanciasSinTope (marca revisa conserva obliga)

def Unica (H : ℕ) := ∀{α : ℚ} {L n j : ℕ},Franja α L n → 0<j →
  Paralela L n (n+j) → Techo H L n j → j=6

theorem por_lectura (r : revisa (3^H) k raiz=true) : Unica H := by
  intro α L n j w a h u
  obtain ⟨i,l,g,t,b⟩ := primera w h
  exact obliga g t b (baja u l) a le_rfl (fin g t) r

theorem faltan (c : Unica H) (w : Franja α L n) (a : 0<j) (t : j≠6)
    (h : Paralela L n (n+j)) :
    ∃i≤L,peso i n+(H+1)≤peso i (n+j) := by
  have g : ¬Techo H L n j := fun b=>t (c w a h b)
  unfold Techo at g
  push Not at g
  obtain ⟨i,l,p⟩ := g
  exact ⟨i,l,by omega⟩

end CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho
#print axioms CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho.por_lectura
#print axioms CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho.faltan
