import CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho

/- Codex B · R1988 · Avocetas. Si sólo queda seis hasta un exceso H, toda otra reunión ordenada obliga a una visita que rebasa la de la guía por un factor mayor que tres elevado a la suma de H y uno. -/
namespace CodexBAvocetasUnaCotaParaElTamanoDeLaExcursionDelVecino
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
open CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho (Unica por_lectura faltan)

theorem salto (h : Paralela L n (n+j)) (t : i≤L)
    (b : peso i n+(H+1)≤peso i (n+j)) :
    3^(H+1)*(2*iterar i n+1)≤2*iterar i (n+j)+1 := by
  have e : 3^(H+1)≤potencia i n (n+j) := Nat.pow_le_pow_right (by decide)
    (show H+1≤peso i (n+j)-peso i n by omega)
  exact (Nat.mul_le_mul_right _ e).trans (cubierto h t)

theorem grande (h : Paralela L n (n+j)) (t : i≤L)
    (b : peso i n+(H+1)≤peso i (n+j)) :
    3^(H+1)*iterar i n+(3^(H+1)-1)/2≤ iterar i (n+j) := by
  have e := salto h t b
  have m : 0<3^H := by positivity
  rw [mul_add,mul_one,←mul_assoc,mul_comm _ 2,mul_assoc] at e
  omega

theorem visita (c : Unica H) (w : Franja α L n) (a : 0<j) (t : j≠6)
    (h : Paralela L n (n+j)) :
    ∃i,0< i ∧ i<L ∧ peso i n+(H+1)≤peso i (n+j) ∧
    3^(H+1)*iterar i n+(3^(H+1)-1)/2≤ iterar i (n+j) := by
  obtain ⟨i,l,p⟩ := faltan c w a t h
  refine ⟨i,?_,?_,p,grande h l p⟩
  · by_contra! z
    rw [show i=0 by omega,peso,peso] at p
    omega
  exact l.lt_of_ne (by rintro rfl;have := h.2.1;omega)

end CodexBAvocetasUnaCotaParaElTamanoDeLaExcursionDelVecino
#print axioms CodexBAvocetasUnaCotaParaElTamanoDeLaExcursionDelVecino.salto
#print axioms CodexBAvocetasUnaCotaParaElTamanoDeLaExcursionDelVecino.grande
#print axioms CodexBAvocetasUnaCotaParaElTamanoDeLaExcursionDelVecino.visita
