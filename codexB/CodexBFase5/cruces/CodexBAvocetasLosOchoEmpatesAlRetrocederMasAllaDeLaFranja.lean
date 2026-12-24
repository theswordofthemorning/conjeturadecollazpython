import CodexBAvocetasLaSeparacionNueveNecesitariaPasarDeNueveCuartos

/- Codex B · R2068 · Avocetas. Se guarda cada fase normalizada completa, sin recortarla a la franja inicial. La lectura desde un ejemplo de naturales produce un estado real del árbol con potencia acotada. -/
namespace CodexBAvocetasLosOchoEmpatesAlRetrocederMasAllaDeLaFranja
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

structure Muestra where
  r : ℕ
  d : ℕ
  n : ℕ
  y : ℕ
  p : ℕ
  l : ℕ
  u : ℕ

def tabla : List Muestra := [
  ⟨4,1,2,2,9,24,27⟩,
  ⟨5,1,22,20,27,54,72⟩,
  ⟨32,9,3844034294,3120703355,3486784401,7346640384,7739670528⟩,
  ⟨33,6,2562689529,3120703355,10460353203,14693280768,15479341056⟩,
  ⟨34,12,5125379058,3120703355,10460353203,29386561536,30958682112⟩,
  ⟨34,13,5125379058,3120703355,10460353203,29386561536,30958682112⟩,
  ⟨35,8,26323411617,24041409761,31381059609,58773123072,61917364224⟩,
  ⟨37,11,80910866646,55422469370,94143178827,235092492288,247669456896⟩]

def copia (m : Muestra) : Estado := ⟨m.p,m.l,m.u,1,m.d⟩

def calca (m : Muestra) (v : Estado) :=
  v.p=m.p ∧ v.l=m.l ∧ v.u=m.u ∧ v.q=1 ∧ v.d=m.d

theorem identifica {m : Muestra} (g : calca m v) : v=copia m := by
  cases v
  simp only [calca] at g
  rcases g with ⟨rfl,rfl,rfl,rfl,rfl⟩
  rfl

def observa (E : ℕ) : ℕ → ℕ → ℕ → Option Estado
  | 0,_,_ => some raiz
  | k+1,z,y =>
    match observa E k (T z) (T y) with
    | none => none
    | some v =>
      if pasa (3^E) v (z%2) (y%2) then some (previo v (z%2) (y%2)) else none

theorem demuestra (e : observa E k z y=some v) : Acotada E k v := by
  induction k generalizing z y v with
  | zero =>
    simp only [observa,Option.some.injEq] at e
    subst v
    exact Acotada.base
  | succ k ih =>
    rw [observa] at e
    split at e
    · contradiction
    · rename_i t p
      split at e
      · rename_i b
        obtain ⟨g,d⟩ := CodexBAvocetasLaPruebaLocalQueEmiteUnPuntoDeLaLista.primer b (by omega) (by omega)
        injection e with l
        subst v
        exact Acotada.mas (ih p) g d
      contradiction

end CodexBAvocetasLosOchoEmpatesAlRetrocederMasAllaDeLaFranja
#print axioms CodexBAvocetasLosOchoEmpatesAlRetrocederMasAllaDeLaFranja.identifica
#print axioms CodexBAvocetasLosOchoEmpatesAlRetrocederMasAllaDeLaFranja.demuestra
