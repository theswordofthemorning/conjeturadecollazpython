import CodexBAvocetasLaDivisionExactaDelLectorDeterminaElBitDelVecino

/- Codex B · R2041 · Avocetas. El estado se contrasta con las dos visitas a la misma fecha. El exceso aparece como un producto de enteros y el orden de los pesos es consecuencia de esa igualdad. -/
namespace CodexBAvocetasUnaRamaAceptadaRespetaLosPesosYLasVisitas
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

def Sigue (v : Estado) (α : ℚ) (i n x : ℕ) :=
    Entre v.p v.l v.u (relativa α i n) ∧ v.q*3^peso i n=3^peso i x ∧
    iterar i x=v.q*iterar i n+v.d

theorem orden (e : Sigue v α i n x) (h : Sano v) : peso i n≤peso i x := by
  have z : 3^peso i n≤3^peso i x := (Nat.le_mul_of_pos_left _ h.2.2.2.2).trans_eq e.2.1
  exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp z

theorem separa (p : Paso v a t) (e : Sigue (previo v a t) α i n x) :
    iterar i n< iterar i x := by
  obtain ⟨_,q,d,_⟩ := normal p
  rw [e.2.2]
  exact (Nat.le_mul_of_pos_left _ q).trans_lt (Nat.lt_add_of_pos_right d)

theorem sigue (h : Sano v) (p : Paso v a t) (w : Franja α L n) (k : i<L)
    (e : Sigue (previo v a t) α i n x) : Sigue v α (i+1) n x := by
  obtain ⟨r,g⟩ := paso_guia h p w k e.1
  obtain ⟨f,m⟩ := paso_rival p r e.2.2
  exact ⟨g,peso_nuevo p r f e.2.1,by rw [visita,visita,m]⟩

end CodexBAvocetasUnaRamaAceptadaRespetaLosPesosYLasVisitas
#print axioms CodexBAvocetasUnaRamaAceptadaRespetaLosPesosYLasVisitas.orden
#print axioms CodexBAvocetasUnaRamaAceptadaRespetaLosPesosYLasVisitas.separa
#print axioms CodexBAvocetasUnaRamaAceptadaRespetaLosPesosYLasVisitas.sigue
