import CodexBAvocetasAlcanzarUnFinalDeLaListaEquivaleALosPlazosUniformes

/- Codex B · R2030 · Avocetas. Para todos los plazos basta usar la misma lista finita. Los largos van de diez a ciento treinta y uno. Los desplazamientos son impares entre 1093 y 143793. -/
namespace CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos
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
open CodexBAvocetasUnaListaFinitaDeFinalesParaTodasLasReunionesOrdenadas (Ficha Llega llega corta_pareja cierra)
open CodexBAvocetasAlcanzarUnFinalDeLaListaEquivaleALosPlazosUniformes (Alcanza necesaria suficiente equivalente)

theorem entero (h : Ficha H F r z D) : 3^H<2^r := by
  obtain ⟨_,_,⟨i,_,t,_,w⟩,v⟩ := h
  have a := v.2.2.1
  have b : 1<3*inversa r z := t.trans_lt (w _ le_rfl).2
  rw [inversa,←mul_div_assoc,lt_div_iff₀ (by positivity),one_mul] at b
  have q : 3^peso r z<3*2^r := by exact_mod_cast b
  have c := Nat.pow_le_pow_right (by decide : 0<3) (show H+1≤peso r z by omega)
  rw [pow_succ] at c
  omega

theorem impar (h : Ficha H F r z D) : D%2=1 := by
  have a := h.2.2.2.1
  have b := h.2.2.2.2.1
  rw [rival,Nat.add_mod,Nat.mul_mod,a,CodexBAvocetasLaFirmaDelSufijo.impar] at b
  omega

theorem corta_seis : Cola 6 131 := lector hasta_seis

theorem final_seis (h : Ficha 6 131 r z D) :
    10≤r ∧ r≤131 ∧ z<2^r ∧ 1093≤D ∧ D≤143793 ∧ D%2=1 := by
  have b := entero h
  have t : 10≤r := by
    by_contra! v
    exact (by decide : ¬3^6<2^9) (b.trans_le (Nat.pow_le_pow_right (by decide) (show r≤9 by omega)))
  obtain ⟨_,u,p,q⟩ := h.1
  have a := impar h
  have z₁ := h.2.1
  norm_num at p q
  omega

theorem exacta (M : ℕ) :
    Plazos (M+1) ↔ Alcanza 6 131 M (CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble.origen M) :=
  equivalente seis_cota corta_seis (CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble.centro M).2

end CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos
#print axioms CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos.entero
#print axioms CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos.impar
#print axioms CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos.corta_seis
#print axioms CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos.final_seis
#print axioms CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos.exacta
