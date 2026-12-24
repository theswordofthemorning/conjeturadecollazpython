import CodexBAvocetasElEstadoDeNueveEsRealYFallaLaCondicionDeApertura

/- Codex B · R2070 · Avocetas. Cada vez que la potencia vuelve a uno se consulta el estado completo junto con la fecha. Agotar la profundidad sin terminar el recorrido deja la comprobación negativa. -/
namespace CodexBAvocetasLaListaDeOchoSeCompruebaEnCadaRegresoAEmpate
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

def fila (i : ℕ) (v : Estado) (m : Muestra) :=
  decide (m.r=i ∧ v.p=m.p ∧ v.l=m.l ∧ v.u=m.u ∧ v.q=1 ∧ v.d=m.d)

def lee_tabla (i : ℕ) (v : Estado) : Bool :=
  v.q != 1 || v.d == 0 || tabla.any (fila i v)

def agota (E : ℕ) : ℕ → ℕ → Estado → Bool
  | 0,_,_ => false
  | k+1,i,v =>
    lee_tabla i v &&
    ((!pasa (3^E) v 0 0) || agota E k (i+1) (previo v 0 0)) &&
    ((!pasa (3^E) v 0 1) || agota E k (i+1) (previo v 0 1)) &&
    ((!pasa (3^E) v 1 0) || agota E k (i+1) (previo v 1 0)) &&
    ((!pasa (3^E) v 1 1) || agota E k (i+1) (previo v 1 1))

theorem ramas (g : agota E (k+1) i v=true) (p : Paso v a t)
    (l : (previo v a t).q≤3^E) : agota E k (i+1) (previo v a t)=true := by
  have r := uno p l
  obtain ⟨p₁,p₂,_⟩ := p
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;>
    simp only [agota,r,Bool.not_true,Bool.false_or,Bool.and_eq_true] at g <;> tauto

theorem listado (g : agota E F 0 raiz=true) (b : Acotada E i v) :
    ∃k,agota E (k+1) i v=true := by
  induction b with
  | base =>
    cases F with
    | zero => simp [agota] at g
    | succ k => exact ⟨k,g⟩
  | mas _ p l ih =>
    obtain ⟨k,r⟩ := ih
    have z := ramas r p l
    cases k with
    | zero => simp [agota] at z
    | succ k => exact ⟨k,z⟩

end CodexBAvocetasLaListaDeOchoSeCompruebaEnCadaRegresoAEmpate
#print axioms CodexBAvocetasLaListaDeOchoSeCompruebaEnCadaRegresoAEmpate.ramas
#print axioms CodexBAvocetasLaListaDeOchoSeCompruebaEnCadaRegresoAEmpate.listado
