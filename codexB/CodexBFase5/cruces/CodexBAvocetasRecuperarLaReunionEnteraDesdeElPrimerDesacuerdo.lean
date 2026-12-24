import CodexBAvocetasLaAperturaSePuedeBuscarEnElPrimerDesacuerdo

/- Codex B · R2065 · Avocetas. La prueba del desplazamiento al separarse es suficiente. Se construye la fase, se restaura el prefijo compartido de paridades y se recorre el resto hacia delante. -/
namespace CodexBAvocetasRecuperarLaReunionEnteraDesdeElPrimerDesacuerdo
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

theorem reconstruye (b : Vuelve raiz k v) (q : v.q=1) (a : Clave s m u v.d)
    (g : Cambio s m α β) (e : Entre v.p v.l v.u β) :
    ∃n<2^(s+k),Franja α (s+k) n ∧ Paralela (s+k) n (n+2^s*u) := by
  obtain ⟨n,p,w⟩ := realiza g.1 g.2.1 (s+k)
  obtain ⟨r,h⟩ := coincide w (show s≤s+k by omega) g
  have y : Sigue v α s n (n+2^s*u) := by
    rw [Sigue,q,h,(alzar ..).2,(alzar ..).1,r,one_mul,one_mul,a.2.2.2.1]
    exact ⟨e,rfl,rfl⟩
  obtain ⟨z,o,_⟩ := prueba b w rfl y
  have f : 3^peso (s+k) n=3^peso (s+k) (n+2^s*u) := by simpa [raiz] using z.2.1
  refine ⟨n,p,w,?_,Nat.pow_right_injective (by decide : 1<3) f,?_⟩
  · simpa [raiz] using z.2.2.symm
  intro i l
  rcases le_total i s with t|t
  · exact (igual t).symm.le
  exact o _ t l

theorem cubre (b : Vuelve raiz k v) (p : Separa s v) (l : s+k<H) : Plazos H := by
  obtain ⟨q,m,u,a,α,β,g,e⟩ := p
  obtain ⟨n,_,w,z⟩ := reconstruye b q a g e
  have f := (intervalo w z).2
  exact (exacto H).1.mpr ⟨s+k,2^s*u,l,by omega,a.2.2.1,α,n,w,z⟩

theorem primer (H : ℕ) :
    Plazos H ↔ ∃s k v,s+k<H ∧ 0<k ∧ Vuelve raiz k v ∧ Separa s v := by
  constructor
  · intro p
    obtain ⟨L,j,l,_,a,α,n,w,h⟩ := (exacto H).1.mp p
    obtain ⟨M,u,t,r,y⟩ := primera w h
    obtain ⟨s,k,v,g,z⟩ := aparece t r y a
    exact ⟨s,k,v,by omega,z⟩
  rintro ⟨s,k,v,l,_,b,p⟩
  exact cubre b p l

end CodexBAvocetasRecuperarLaReunionEnteraDesdeElPrimerDesacuerdo
#print axioms CodexBAvocetasRecuperarLaReunionEnteraDesdeElPrimerDesacuerdo.reconstruye
#print axioms CodexBAvocetasRecuperarLaReunionEnteraDesdeElPrimerDesacuerdo.cubre
#print axioms CodexBAvocetasRecuperarLaReunionEnteraDesdeElPrimerDesacuerdo.primer
