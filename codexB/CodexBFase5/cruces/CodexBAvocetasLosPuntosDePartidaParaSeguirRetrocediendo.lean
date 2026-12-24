import CodexBAvocetasElRetrocesoHastaElUltimoCruceSoloUsaPotenciasAcotadas

/- Codex B · R2047 · Avocetas. El último cruce deja un estado con potencia fija y desplazamiento no divisible por tres. Los pasos del resto de la búsqueda se inician en ese estado. -/
namespace CodexBAvocetasLosPuntosDePartidaParaSeguirRetrocediendo
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (intervalo)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (Rota)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto atajo)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa avanza lee visita)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia)
open CodexBAvocetasLaTransicionEnteraDeLasDosVisitas (doble)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion (Estado Responde raiz inicio fin previo regresa)
open CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal (pasa)
open CodexBAvocetasElLectorInversoTambienAcotaLasColasDelEncuentro (un_paso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u w x y z A B C D E F G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ} {v v₀ v₁ v₂ : Estado}
open CodexBAvocetasTodaFaseDeLaFranjaTieneUnOrigenParaCualquierLargo (realiza)
open CodexBAvocetasLosExtremosDelIntervaloQueSeLeeAlReves (Sano Paso normal baja franja)
open CodexBAvocetasElCaminoInversoFijaTambienElPasoDirectoDeLaGuia (ida paso_guia)
open CodexBAvocetasLaDivisionExactaDelLectorDeterminaElBitDelVecino (paso_rival peso_nuevo)
open CodexBAvocetasUnaRamaAceptadaRespetaLosPesosYLasVisitas (Sigue orden separa sigue)
open CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto (Vuelve sano prolonga prueba)
open CodexBAvocetasUnaDistanciaAdmisibleAlFinalDelRetrocesoProduceUnaPrimeraReunion (Abre borde_izq produce)
open CodexBAvocetasCadaTramoAlineadoDaUnCaminoDelLector (marcha recorre desde_fin reconstruye)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (ConAtajo)
open CodexBAvocetasUnCaminoDesdeLaRaizEquivaleALosPlazos (plazo alcanza pregunta)
open CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho (Unica)
open CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso (seis_cota)
open CodexBAvocetasLaUltimaVezQueElVecinoSuperaUnExcesoFijo (Cola)
open CodexBAvocetasLaUltimaBajadaDeExcesoDeterminaLasDosParidades (Corte existe)
open CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho (inferior superior)
open CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos (corta_seis)
open CodexBAvocetasElDesplazamientoDeUnRivalRealNuncaEsMultiploDeTres (ternario)
open CodexBAvocetasElRetrocesoHastaElUltimoCruceSoloUsaPotenciasAcotadas (Acotada libre cubierta)

def Punto (E F r : ℕ) (v : Estado) :=
  r≤F ∧ v.q=3^(E+1) ∧ v.d%3≠0 ∧
  ∃k u,r=k+1 ∧ Acotada E k u ∧ Paso u 1 0 ∧ v=previo u 1 0

theorem origen_punto (z : Punto E F r v) : Vuelve raiz r v := by
  obtain ⟨_,_,_,_,_,rfl,c,p,rfl⟩ := z
  exact Vuelve.agrega (libre c) p

theorem en_cruce (w : Franja α L n) (h : Paralela L n (n+j)) (b : Rota L n (n+j))
    (z : Corte E F L n j i) :
    ∃v,Punto E F (L-i) v ∧ Responde v α i n j := by
  obtain ⟨_,l,t,a,c,f,g⟩ := z
  obtain ⟨v,p,e⟩ := cubierta w h b (show i+1+(L-(i+1))=L by omega)
    (fun s r u=>g s r u)
  have m := marcha w h b l e
  have d := regresa w h l e
  rw [c,f] at m d
  have q : (previo v 1 0).q=3^(E+1) := by rw [d.2.2.1,potencia,a,Nat.add_sub_cancel_left]
  refine ⟨_,⟨by omega,q,?_,_,v,by omega,p,m,rfl⟩,d⟩
  intro y
  have u := CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas.descompone h l.le
  rw [←d.2.2.1,←d.2.2.2,q,pow_succ,mul_comm _ 3,mul_assoc] at u
  have k := (ternario (show iterar i (n+j)%3=0 by omega)).1
  omega

end CodexBAvocetasLosPuntosDePartidaParaSeguirRetrocediendo
#print axioms CodexBAvocetasLosPuntosDePartidaParaSeguirRetrocediendo.origen_punto
#print axioms CodexBAvocetasLosPuntosDePartidaParaSeguirRetrocediendo.en_cruce
