import CodexBAvocetasCadaFinalDelCatalogoSeDecideEnUnRestoBinario

/- Codex B · R2027 · Avocetas. El perfil tras el último cruce se reconoce con una de sus propias inversas. Basta ensayar las posiciones desde cero hasta el largo restante sobre un único resto. -/
namespace CodexBAvocetasSoloSeNecesitanFasesDeLosPropiosUltimosPasos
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

def Admite (r z : ℕ) := ∃i≤r,1≤ inversa i z ∧ inversa i z<2 ∧ BandaLarga (inversa i z) r z

theorem corta (w : Franja α L n) (b : i<L) (p : iterar i n%2=1) :
    α/inversa i n<2 ∧ BandaLarga (α/inversa i n) (L-i) (iterar i n) := by
  have t := positiva i n
  refine ⟨(div_lt_iff₀ t).mpr (menos_de_dos w b p),fun j a=>?_⟩
  have q := w.2.2 (i+j) (by omega)
  rw [encadena] at q
  rw [le_div_iff₀ t,div_lt_iff₀ t]
  constructor <;> linarith only [q.1,q.2]

theorem traslada_fase (w : BandaLarga β r z) (b : z≡x [MOD 2^r]) : BandaLarga β r x := by
  intro j l
  rw [show inversa j x=inversa j z by rw [inversa,inversa,decide_pesos.mp b _ l]]
  exact w _ l

theorem admite (w : BandaLarga β r x) (t : β<2) : Admite r x := by
  have p : (range (r+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨i,g,h⟩ := exists_max_image _ (fun i=>inversa i x) p
  have l := Nat.le_of_lt_succ (mem_range.mp g)
  have a := (w i l).1
  refine ⟨i,l,?_,a.trans_lt t,fun j u=>⟨h _ (mem_range.mpr (by omega)),a.trans_lt (w j u).2⟩⟩
  simpa [inversa,peso] using h 0 (mem_range.mpr (by omega))

theorem comprueba (w : Franja α L n) (b : i<L) (p : iterar i n%2=1) :
    Admite (L-i) (iterar i n%2^(L-i)) := by
  obtain ⟨t,h⟩ := corta w b p
  exact admite (traslada_fase h (Nat.mod_modEq ..).symm) t

end CodexBAvocetasSoloSeNecesitanFasesDeLosPropiosUltimosPasos
#print axioms CodexBAvocetasSoloSeNecesitanFasesDeLosPropiosUltimosPasos.corta
#print axioms CodexBAvocetasSoloSeNecesitanFasesDeLosPropiosUltimosPasos.traslada_fase
#print axioms CodexBAvocetasSoloSeNecesitanFasesDeLosPropiosUltimosPasos.admite
#print axioms CodexBAvocetasSoloSeNecesitanFasesDeLosPropiosUltimosPasos.comprueba
