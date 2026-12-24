import CodexBAvocetasLosOchoEmpatesAlRetrocederMasAllaDeLaFranja

/- Codex B · R2069 · Avocetas. Las ocho filas del control se realizan con dos naturales y un destino comprobados. El intervalo de la fila nueve acaba antes del corte que admitiría el único comienzo posible. -/
namespace CodexBAvocetasElEstadoDeNueveEsRealYFallaLaCondicionDeApertura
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

def ve (m : Muestra) : Bool :=
  match observa 6 m.r m.n (m.n+m.d) with
  | none => false
  | some v =>
    decide (v.p=m.p ∧ v.l=m.l ∧ v.u=m.u ∧ v.q=1 ∧ v.d=m.d ∧
      iterar m.r m.n=m.y ∧ iterar m.r (m.n+m.d)=m.y)

theorem regresa {m : Muestra} (t : ve m=true) :
    Acotada 6 m.r (copia m) ∧ iterar m.r m.n=m.y ∧ iterar m.r (m.n+m.d)=m.y := by
  rw [ve] at t
  split at t
  · contradiction
  rename_i z e
  obtain ⟨a,b,c,q,d,r,u⟩ := of_decide_eq_true t
  have v : z=copia m := identifica ⟨a,b,c,q,d⟩
  rw [v] at e
  exact ⟨demuestra e,r,u⟩

theorem ocho {m : Muestra} (b : m∈tabla) :
    Acotada 6 m.r (copia m) ∧ iterar m.r m.n=m.y ∧ iterar m.r (m.n+m.d)=m.y := by
  have e : tabla.all ve=true := by decide +kernel
  exact regresa (List.all_eq_true.mp e m b)

def fila_nueve : Muestra := ⟨32,9,3844034294,3120703355,3486784401,7346640384,7739670528⟩

theorem nueve_real :
    Acotada 6 32 (copia fila_nueve) ∧ ∀s,¬Separa s (copia fila_nueve) := by
  have b : fila_nueve∈tabla := by simp [fila_nueve,tabla]
  have c := (ocho b).1
  refine ⟨c,fun s t=>?_⟩
  have y := (nueve (sano (libre c)) rfl rfl).mp t
  exact (by decide : ¬9*(copia fila_nueve).p<4*(copia fila_nueve).u) y.2

end CodexBAvocetasElEstadoDeNueveEsRealYFallaLaCondicionDeApertura
#print axioms CodexBAvocetasElEstadoDeNueveEsRealYFallaLaCondicionDeApertura.regresa
#print axioms CodexBAvocetasElEstadoDeNueveEsRealYFallaLaCondicionDeApertura.ocho
#print axioms CodexBAvocetasElEstadoDeNueveEsRealYFallaLaCondicionDeApertura.nueve_real
