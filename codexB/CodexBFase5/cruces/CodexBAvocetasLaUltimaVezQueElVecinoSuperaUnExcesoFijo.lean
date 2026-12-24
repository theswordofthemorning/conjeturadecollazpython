import CodexBAvocetasElLectorInversoTambienAcotaLasColasDelEncuentro

/- Codex B · R2021 · Avocetas. Si el lector termina con F pasos, el último exceso mayor que H aparece a F pasos o menos de la primera reunión. Se mantiene libre toda la trayectoria anterior. -/
namespace CodexBAvocetasLaUltimaVezQueElVecinoSuperaUnExcesoFijo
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

def Cola (H F : ℕ) := ∀{α : ℚ} {L n j r : ℕ},Franja α L n → Paralela L n (n+j) →
    Rota L n (n+j) → r≤L →
    (∀s,r≤s → s<L → peso s (n+j)≤peso s n+H) → L<r+F

theorem lector (p : revisa (3^H) F raiz=true) : Cola H F :=
  fun w h b a u=>baja w h b le_rfl (fin w h) p a u

theorem ultimo_exceso (c : Unica H) (v : Cola H F) (w : Franja α L n)
    (h : Paralela L n (n+j)) (b : Rota L n (n+j)) (a : 0<j) (t : j≠6) :
    ∃i,i<L ∧ L≤ i+F ∧ peso i n+H<peso i (n+j) ∧
      ∀s,i<s → s≤L → peso s (n+j)≤peso s n+H := by
  have q := h.2.1
  obtain ⟨k,g,z⟩ := faltan c w a t h
  have kg : k<L := g.lt_of_ne (by rintro rfl;omega)
  let A := (range L).filter fun i=>peso i n+H<peso i (n+j)
  have p : A.Nonempty := ⟨k,mem_filter.mpr ⟨mem_range.mpr kg,by omega⟩⟩
  let i := A.max' p
  obtain ⟨g₁,g₂⟩ := mem_filter.mp (A.max'_mem p)
  have l : i<L := mem_range.mp g₁
  have u : ∀s,i<s → s≤L → peso s (n+j)≤peso s n+H := by
    intro s r f
    by_contra! d
    have sl : s<L := f.lt_of_ne (by rintro rfl;omega)
    exact r.not_ge (A.le_max' s (mem_filter.mpr ⟨mem_range.mpr sl,d⟩))
  have y := v w h b l (fun s r f=>u s r f.le)
  exact ⟨i,l,by omega,g₂,u⟩

end CodexBAvocetasLaUltimaVezQueElVecinoSuperaUnExcesoFijo
#print axioms CodexBAvocetasLaUltimaVezQueElVecinoSuperaUnExcesoFijo.lector
#print axioms CodexBAvocetasLaUltimaVezQueElVecinoSuperaUnExcesoFijo.ultimo_exceso
