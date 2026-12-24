import CodexBAvocetasSoloSeNecesitanFasesDeLosPropiosUltimosPasos

/- Codex B · R2028 · Avocetas. Los largos r, desplazamientos D y restos z están acotados independientemente de la distancia inicial y del largo total. Llegar a una de las fichas con el exceso correcto basta para la igualdad final. -/
namespace CodexBAvocetasUnaListaFinitaDeFinalesParaTodasLasReunionesOrdenadas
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
open CodexBAvocetasLaUltimaBajadaDeExcesoDeterminaLasDosParidades (Corte baja_uno existe)
open CodexBAvocetasLaCuentaQueFaltaDesdeElUltimoCruce (queda menos_de_dos resto)
open CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho (identidad_distancia inferior superior)
open Reinicios (alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (decide_pesos)
open CodexBAvocetasLosDatosDeUnFinalDeLargoAcotado (Salida Marca ultima cubre)
open CodexBAvocetasCadaFinalDelCatalogoSeDecideEnUnRestoBinario (rival desplaza traslada reduce)
open CodexBAvocetasCualquierPausaInteriorAbreElIntervaloAdecuado (BandaLarga)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta extiende)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (reducida)
open CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta (ancla)
open CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases (Centro lado fila)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto)
open CodexBAvocetasSoloSeNecesitanFasesDeLosPropiosUltimosPasos (Admite corta traslada_fase admite comprueba)

def Ficha (H F r z D : ℕ) := Marca H F r D ∧ z<2^r ∧ Admite r z ∧
    Salida H r z (rival H D z)

def Llega (H F r D z y : ℕ) :=
    Ficha H F r (z%2^r) D ∧ y=rival H D z

theorem llega (c : Unica H) (v : Cola H F) (w : Franja α L n)
    (h : Paralela L n (n+j)) (b : Rota L n (n+j)) (a : 0<j) (t : j≠6) :
    ∃i D,0< i ∧ i<L ∧ peso i (n+j)=peso i n+(H+1) ∧
      Llega H F (L-i) D (iterar i n) (iterar i (n+j)) := by
  obtain ⟨i,g⟩ := existe c v w h b a t
  obtain ⟨D,p,e,y⟩ := cubre w h b g
  obtain ⟨l,u,_,q,o,_⟩ := g
  rw [e] at y
  exact ⟨i,D,l,u,q,⟨p,Nat.mod_lt _ (by positivity),comprueba w u o,(reduce p.1).mp y⟩,e⟩

theorem corta_pareja (t : Llega H F r D z y) : Salida H r z y := by
  rw [t.2]
  exact (reduce t.1.1.1).mpr t.1.2.2.2

theorem cierra (p : peso i (n+j)=peso i n+(H+1))
    (t : Llega H F r D (iterar i n) (iterar i (n+j))) : Junta (i+r) n j := by
  have a := corta_pareja t
  refine ⟨by rw [sumar,sumar,a.2.2.2.1],?_⟩
  rw [suma,suma,p,a.2.2.1]
  omega

end CodexBAvocetasUnaListaFinitaDeFinalesParaTodasLasReunionesOrdenadas
#print axioms CodexBAvocetasUnaListaFinitaDeFinalesParaTodasLasReunionesOrdenadas.llega
#print axioms CodexBAvocetasUnaListaFinitaDeFinalesParaTodasLasReunionesOrdenadas.corta_pareja
#print axioms CodexBAvocetasUnaListaFinitaDeFinalesParaTodasLasReunionesOrdenadas.cierra
