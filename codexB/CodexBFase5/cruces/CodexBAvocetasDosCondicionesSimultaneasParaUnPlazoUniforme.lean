import CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso

/- Codex B · R1990 · Avocetas. La distancia inicial y la mayor excursión de un mismo par han de rebasar simultáneamente las barreras de la lectura directa y de la inversa. -/
namespace CodexBAvocetasDosCondicionesSimultaneasParaUnPlazoUniforme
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
open CodexBAvocetasUnaCotaParaElTamanoDeLaExcursionDelVecino (salto grande visita)
open CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso (seis_cota)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasTreintaYDosMillonesDePasosDelRival (conjunto)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos)

def Cumbres (H J E : ℕ) := ∃L j,L+1≤H ∧ 8*j≤3*L ∧ J<j ∧ j%6=4 ∧
  ∃α n,Franja α L n ∧ Paralela L n (n+j) ∧
  ∃i,0< i ∧ i<L ∧ peso i n+(E+1)≤peso i (n+j) ∧
    3^(E+1)*iterar i n+(3^(E+1)-1)/2≤ iterar i (n+j)

theorem necesaria (a : Descartadas J) (u : Unica E) (p : Plazos H) : Cumbres H J E := by
  obtain ⟨L,j,t,v,b,α,n,w,h⟩ := (exacto H).1.mp p
  have r : J<j := lt_of_not_ge fun l=>a j l b ⟨L,b,α,n,w,h⟩
  exact ⟨L,j,t,v,r,b,α,n,w,h,visita u w (by omega) (by omega) h⟩

theorem certificada (p : Plazos H) : Cumbres H 24574 6 :=
  necesaria CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo.lista seis_cota p

theorem externa (a : conjunto) (u : Unica 11) (p : Plazos H) :
    Cumbres H 11999998 11 := necesaria a u p

end CodexBAvocetasDosCondicionesSimultaneasParaUnPlazoUniforme
#print axioms CodexBAvocetasDosCondicionesSimultaneasParaUnPlazoUniforme.necesaria
#print axioms CodexBAvocetasDosCondicionesSimultaneasParaUnPlazoUniforme.certificada
#print axioms CodexBAvocetasDosCondicionesSimultaneasParaUnPlazoUniforme.externa
