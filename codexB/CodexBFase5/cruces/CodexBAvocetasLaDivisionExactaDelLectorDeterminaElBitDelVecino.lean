import CodexBAvocetasElCaminoInversoFijaTambienElPasoDirectoDeLaGuia

/- Codex B · R2040 · Avocetas. Las ecuaciones de cada paso reconstruyen la paridad del rival y la relación de sus dos imágenes. La potencia sigue midiendo el exceso de impares sin truncar ninguna resta. -/
namespace CodexBAvocetasLaDivisionExactaDelLectorDeterminaElBitDelVecino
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

theorem paso_rival (p : Paso v a t) (r : x%2=a)
    (e : y=(previo v a t).q*x+(previo v a t).d) :
    y%2=t ∧ T y=v.q*T x+v.d := by
  obtain ⟨_,_,_,g,h⟩ := normal p
  have m : 3^t*y+t=2*(v.q*T x+v.d) := by
    calc
      _ = ((previo v a t).q*3^t)*x+(3^t*(previo v a t).d+t) := by rw [e];ring
      _ = v.q*(3^a*x+a)+2*v.d := by rw [←g,←h];ring
      _ = v.q*(2*T x)+2*v.d := by rw [doble,r]
      _ = _ := by ring
  have f : y%2=t := by
    rcases (show t=0 ∨ t=1 by have := p.2.1;omega) with rfl|rfl
    · rw [pow_zero] at m
      omega
    rw [pow_one] at m
    omega
  refine ⟨f,Nat.eq_of_mul_eq_mul_left (by decide : 0<2) ?_⟩
  rw [doble,f,m]

theorem peso_nuevo (p : Paso v a t) (g : iterar i n%2=a) (f : iterar i x%2=t)
    (e : (previo v a t).q*3^peso i n=3^peso i x) :
    v.q*3^peso (i+1) n=3^peso (i+1) x := by
  have m := (normal p).2.2.2.1
  rw [partes,partes,g,f,pow_add,pow_add,←e]
  calc
    _ = v.q*3^a*3^peso i n := by ring
    _ = _ := by rw [m];ring

end CodexBAvocetasLaDivisionExactaDelLectorDeterminaElBitDelVecino
#print axioms CodexBAvocetasLaDivisionExactaDelLectorDeterminaElBitDelVecino.paso_rival
#print axioms CodexBAvocetasLaDivisionExactaDelLectorDeterminaElBitDelVecino.peso_nuevo
