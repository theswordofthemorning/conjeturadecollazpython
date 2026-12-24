import CodexBAvocetasLaUltimaVezQueElVecinoSuperaUnExcesoFijo

/- Codex B · R2022 · Avocetas. El último cruce del techo es de H más uno a H. El referente da un paso impar y el rival uno par. Quedan a lo sumo F pasos hasta la primera visita común. -/
namespace CodexBAvocetasLaUltimaBajadaDeExcesoDeterminaLasDosParidades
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
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (diferencia)
open CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio (saldo)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (factoriza identidad)
open CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro (Techo antes)
open CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion (Estado Responde raiz previo fin regresa)
open CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal (pasa)
open CodexBAvocetasUnLectorDeSufijosQueExcluyeDistanciasSinTope (revisa conserva)
open CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho (Unica faltan)
open CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso (seis_cota hasta_seis)
open CodexBAvocetasLaDistanciaSeEncuentraEnLaTrayectoriaDelPropioRival (Sufijo)
open CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear (Alinea temprana ambos)
open CodexBAvocetasDosAlturasEnLaTrayectoriaDelMismoRival (corte)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (ultimo)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (Ras)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (positiva)
open CodexBAvocetasElLectorInversoTambienAcotaLasColasDelEncuentro (un_paso baja)
open CodexBAvocetasLaUltimaVezQueElVecinoSuperaUnExcesoFijo (Cola lector ultimo_exceso)

def Corte (H F L n j i : ℕ) :=
  0< i ∧ i<L ∧ L≤ i+F ∧ peso i (n+j)=peso i n+(H+1) ∧
  iterar i n%2=1 ∧ iterar i (n+j)%2=0 ∧
  ∀s,i<s → s≤L → peso s (n+j)≤peso s n+H

theorem baja_uno (p : peso i n+H<peso i (n+j))
    (u : peso (i+1) (n+j)≤peso (i+1) n+H) :
    0< i ∧ peso i (n+j)=peso i n+(H+1) ∧
    iterar i n%2=1 ∧ iterar i (n+j)%2=0 := by
  rw [partes,partes] at u
  have a : 0< i := by
    by_contra! z
    rw [show i=0 by omega,peso,peso] at p
    omega
  omega

theorem existe (c : Unica H) (v : Cola H F) (w : Franja α L n)
    (h : Paralela L n (n+j)) (b : Rota L n (n+j)) (a : 0<j) (t : j≠6) :
    ∃i,Corte H F L n j i := by
  obtain ⟨i,l,r,p,u⟩ := ultimo_exceso c v w h b a t
  obtain ⟨z,e,y,g⟩ := baja_uno p (u (i+1) (by omega) l)
  exact ⟨i,z,l,r,e,y,g,u⟩

end CodexBAvocetasLaUltimaBajadaDeExcesoDeterminaLasDosParidades
#print axioms CodexBAvocetasLaUltimaBajadaDeExcesoDeterminaLasDosParidades.baja_uno
#print axioms CodexBAvocetasLaUltimaBajadaDeExcesoDeterminaLasDosParidades.existe
