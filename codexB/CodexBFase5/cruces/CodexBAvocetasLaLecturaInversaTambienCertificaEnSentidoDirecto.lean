import CodexBAvocetasUnaRamaAceptadaRespetaLosPesosYLasVisitas

/- Codex B · R2042 · Avocetas. Se recorre en orden directo cualquier rama construida desde la reunión. El estado de cada paso está determinado por las visitas y toda igualdad anterior queda excluida. -/
namespace CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto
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

inductive Vuelve (v₀ : Estado) : ℕ → Estado → Prop
  | cero : Vuelve v₀ 0 v₀
  | agrega {k a t : ℕ} {v : Estado} (b : Vuelve v₀ k v) (p : Paso v a t) :
      Vuelve v₀ (k+1) (previo v a t)

theorem sano (b : Vuelve raiz k v) : Sano v := by
  induction b with
  | cero => exact ⟨by decide,by decide,by decide,by decide,by decide⟩
  | agrega _ p ih => exact baja ih p

theorem prolonga (c : Vuelve v₀ k v₁) (d : Vuelve v₁ r v₂) : Vuelve v₀ (k+r) v₂ := by
  induction d with
  | cero => exact c
  | agrega _ p ih => exact Vuelve.agrega ih p

theorem prueba (b : Vuelve raiz k v) (w : Franja α L n) (p : i+k=L)
    (e : Sigue v α i n x) :
    Sigue raiz α L n x ∧ (∀s,i≤s → s≤L → peso s n≤peso s x) ∧
    ∀s,i≤s → s<L → iterar s n< iterar s x := by
  induction b generalizing i with
  | cero =>
    have r : i=L := by omega
    subst i
    exact ⟨e,fun s g t=>by rw [show s=L by omega];exact orden e (sano Vuelve.cero),
      fun _ g t=>by omega⟩
  | agrega b a ih =>
    obtain ⟨m,q,f⟩ := ih (i:=i+1) (by omega) (sigue (sano b) a w (by omega) e)
    refine ⟨m,fun s g t=>?_,fun s g t=>?_⟩
    · rcases g.eq_or_lt with rfl|y
      · exact orden e (baja (sano b) a)
      exact q s y t
    rcases g.eq_or_lt with rfl|y
    · exact separa a e
    exact f s y t

end CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto
#print axioms CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto.sano
#print axioms CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto.prolonga
#print axioms CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto.prueba
