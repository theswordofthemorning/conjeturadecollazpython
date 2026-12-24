import CodexBAvocetasUnaListaFinitaDeFinalesParaTodasLasReunionesOrdenadas

/- Codex B · R2029 · Avocetas. Con un tiempo anterior al tramo final libre dentro de la matriz, la existencia de una llegada a la misma lista finita de finales caracteriza exactamente la respuesta del plazo rival. -/
namespace CodexBAvocetasAlcanzarUnFinalDeLaListaEquivaleALosPlazosUniformes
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

def Alcanza (H F M u : ℕ) :=
  ∃a≤M,CodexBAvocetasElRelojDeLasDiferenciasAdmisibles.Activa (a+1) ∧
  ∃j,j%6=4 ∧ 8*j≤3*M ∧
  ∃i r D,0< i ∧ i+r≤M ∧
    peso i (fila M a u+j)=peso i (fila M a u)+(H+1) ∧
    Llega H F r D (iterar i (fila M a u)) (iterar i (fila M a u+j))

theorem necesaria (c : Unica H) (v : Cola H F) (w : Centro M u)
    (p : Plazos (M+1)) : Alcanza H F M u := by
  obtain ⟨L,j,b,g,t,α,n,h,x⟩ := (exacto _).1.mp p
  obtain ⟨a,l,r,y⟩ := ancla h
  have z := lado w (l.trans (by omega)) r
  have q := CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos.traslada x (by omega) y z
  obtain ⟨k,d,f,e,s⟩ := primera z q
  obtain ⟨i,D,b₁,b₂,o,p₁⟩ := llega c v f e s (by omega) (by omega)
  exact ⟨a,by omega,r,j,t,by omega,i,k-i,D,b₁,by omega,o,p₁⟩

theorem suficiente (w : Centro M u) (h : Alcanza H F M u) : Plazos (M+1) := by
  obtain ⟨a,l,t,j,r,b,i,s,D,_,q,e,y⟩ := h
  exact (CodexBAvocetasUnaMatrizDeIgualdadesDecideTodosLosPresupuestos.prueba w).mpr ⟨a,l,t,j,r,b,extiende (cierra e y) q⟩

theorem equivalente (c : Unica H) (v : Cola H F) (w : Centro M u) :
    Plazos (M+1) ↔ Alcanza H F M u := ⟨necesaria c v w,suficiente w⟩

end CodexBAvocetasAlcanzarUnFinalDeLaListaEquivaleALosPlazosUniformes
#print axioms CodexBAvocetasAlcanzarUnFinalDeLaListaEquivaleALosPlazosUniformes.necesaria
#print axioms CodexBAvocetasAlcanzarUnFinalDeLaListaEquivaleALosPlazosUniformes.suficiente
#print axioms CodexBAvocetasAlcanzarUnFinalDeLaListaEquivaleALosPlazosUniformes.equivalente
