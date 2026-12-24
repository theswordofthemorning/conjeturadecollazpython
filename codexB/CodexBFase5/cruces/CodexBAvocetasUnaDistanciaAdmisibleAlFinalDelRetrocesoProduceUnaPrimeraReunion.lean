import CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto

/- Codex B · R2043 · Avocetas. El extremo inferior del intervalo basta para producir una pareja efectiva. No se acepta una fase ficticia ni una visita común más tardía. -/
namespace CodexBAvocetasUnaDistanciaAdmisibleAlFinalDelRetrocesoProduceUnaPrimeraReunion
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

def Abre (v : Estado) := v.q=1 ∧ v.d%6=4 ∧ 2*v.l<3*v.p

theorem borde_izq (h : Sano v) (a : 2*v.l<3*v.p) :
    ∃α : ℚ,1≤α ∧ α<3/2 ∧ Entre v.p v.l v.u α := by
  have p : 0<(v.p:ℚ) := by exact_mod_cast h.1
  have q : (2:ℚ)*v.l<3*v.p := by exact_mod_cast a
  refine ⟨v.l/(v.p:ℚ),(one_le_div p).mpr (by exact_mod_cast h.2.1),
    (div_lt_iff₀ p).mpr (by linarith only [q]),?_⟩
  unfold Entre
  rw [mul_div_cancel₀ _ p.ne']
  exact ⟨le_rfl,by exact_mod_cast h.2.2.1⟩

theorem produce (b : Vuelve raiz L v) (a : Abre v) :
    ∃α n,n<2^L ∧ Franja α L n ∧ Paralela L n (n+v.d) ∧
      ∀s<L,iterar s n< iterar s (n+v.d) := by
  obtain ⟨α,p,q,g⟩ := borde_izq (sano b) a.2.2
  obtain ⟨n,u,w⟩ := realiza p q L
  have e : Sigue v α 0 n (n+v.d) := by
    simpa [Sigue,relativa,inversa,peso,iterar,a.1] using g
  obtain ⟨h,t,c⟩ := prueba b w (Nat.zero_add L) e
  have r : iterar L (n+v.d)=iterar L n := by simpa [raiz] using h.2.2
  have z : 3^peso L n=3^peso L (n+v.d) := by simpa [raiz] using h.2.1
  exact ⟨α,n,u,w,⟨r.symm,(Nat.pow_right_injective (by decide : 1<3)) z,
    fun _ l=>t _ (by omega) l⟩,fun _ l=>c _ (by omega) l⟩

end CodexBAvocetasUnaDistanciaAdmisibleAlFinalDelRetrocesoProduceUnaPrimeraReunion
#print axioms CodexBAvocetasUnaDistanciaAdmisibleAlFinalDelRetrocesoProduceUnaPrimeraReunion.borde_izq
#print axioms CodexBAvocetasUnaDistanciaAdmisibleAlFinalDelRetrocesoProduceUnaPrimeraReunion.produce
