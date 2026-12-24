import CodexBAvocetasLaListaDeOchoSeCompruebaEnCadaRegresoAEmpate

/- Codex B · R2071 · Avocetas. Para cualquier largo y cualquier intervalo de la fase normalizada completa los ocho empates de la tabla son todos los que admite la lectura inversa con exceso a lo sumo seis. -/
namespace CodexBAvocetasLosOchoEmpatesYNoHayMasHastaSeisDeExceso
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (intervalo)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (Rota)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos ConAtajo)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto atajo)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa rango lee)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion (Estado Responde raiz inicio fin previo regresa)
open CodexBAvocetasTodaFaseDeLaFranjaTieneUnOrigenParaCualquierLargo (realiza)
open CodexBAvocetasLosExtremosDelIntervaloQueSeLeeAlReves (Sano Paso normal franja)
open CodexBAvocetasUnaRamaAceptadaRespetaLosPesosYLasVisitas (Sigue)
open CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto (Vuelve sano prolonga prueba)
open CodexBAvocetasCadaTramoAlineadoDaUnCaminoDelLector (desde_fin)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u w x y z A B C D E F G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ} {v v₀ v₁ v₂ : Estado}
open CodexBAvocetasElPrimerBitDistintoSeLeeEnLaDistancia (igual distancia_hasta separa)
open CodexBAvocetasLaFaseYElPesoDeLaPrimeraDivergencia (Cambio fase_zona zona)
open CodexBAvocetasElExponenteTernarioQuedaFijadoPorLaFechaDeDivergencia (obliga coincide)
open CodexBAvocetasLaDistanciaEnLaPrimeraDiscrepanciaIdentificaElComienzo (Clave limpia tritos exponente fechas)
open CodexBAvocetasLaAperturaSePuedeBuscarEnElPrimerDesacuerdo (Separa aparece)
open CodexBAvocetasRecuperarLaReunionEnteraDesdeElPrimerDesacuerdo (reconstruye cubre primer)
open CodexBAvocetasLasCondicionesDeFaseAlSepararseSonTresComparacionesEnteras (ancho corta exacta)
open CodexBAvocetasLaSeparacionNueveNecesitariaPasarDeNueveCuartos (prueba_local unica impar_multiplo nueve)
open CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal (pasa)
open CodexBAvocetasElRetrocesoHastaElUltimoCruceSoloUsaPotenciasAcotadas (Acotada libre cubierta)
open CodexBAvocetasLaPruebaLocalQueEmiteUnPuntoDeLaLista (uno)
open CodexBAvocetasLosOchoEmpatesAlRetrocederMasAllaDeLaFranja (Muestra tabla copia calca identifica observa demuestra)
open CodexBAvocetasElEstadoDeNueveEsRealYFallaLaCondicionDeApertura (ve regresa ocho nueve_real)
open CodexBAvocetasLaListaDeOchoSeCompruebaEnCadaRegresoAEmpate (fila lee_tabla agota ramas listado)

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

theorem hecha : agota 6 131 0 raiz=true := by decide +kernel

theorem completo (b : Acotada 6 i v) (q : v.q=1) (t : 0<v.d) :
    ∃m∈tabla,m.r=i ∧ v=copia m := by
  obtain ⟨k,z⟩ := listado hecha b
  simp only [agota,Bool.and_eq_true] at z
  have h := z.1.1.1.1
  simp [lee_tabla,q,t.ne'] at h
  obtain ⟨m,l,f⟩ := h
  obtain ⟨a,c⟩ := of_decide_eq_true f
  exact ⟨m,l,a,identifica c⟩

theorem exacto_ocho :
    Acotada 6 i v ∧ v.q=1 ∧ 0<v.d ↔ ∃m∈tabla,m.r=i ∧ v=copia m := by
  constructor
  · rintro ⟨b,q,t⟩
    exact completo b q t
  rintro ⟨m,t,rfl,rfl⟩
  refine ⟨(ocho t).1,rfl,?_⟩
  have z : tabla.all (fun m=>decide (0<m.d))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp z m t)

end CodexBAvocetasLosOchoEmpatesYNoHayMasHastaSeisDeExceso
#print axioms CodexBAvocetasLosOchoEmpatesYNoHayMasHastaSeisDeExceso.hecha
#print axioms CodexBAvocetasLosOchoEmpatesYNoHayMasHastaSeisDeExceso.completo
#print axioms CodexBAvocetasLosOchoEmpatesYNoHayMasHastaSeisDeExceso.exacto_ocho
