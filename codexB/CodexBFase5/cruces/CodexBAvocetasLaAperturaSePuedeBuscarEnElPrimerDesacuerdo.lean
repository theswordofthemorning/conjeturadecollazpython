import CodexBAvocetasLaDistanciaEnLaPrimeraDiscrepanciaIdentificaElComienzo

/- Codex B · R2064 · Avocetas. La parte de paridades iguales desaparece de la búsqueda. Se recupera con su largo único al encontrar un estado de potencia uno con la fase y el desplazamiento pedidos. -/
namespace CodexBAvocetasLaAperturaSePuedeBuscarEnElPrimerDesacuerdo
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

def Separa (s : ℕ) (v : Estado) :=
  v.q=1 ∧ ∃m u,Clave s m u v.d ∧ ∃α β,Cambio s m α β ∧ Entre v.p v.l v.u β

theorem aparece (w : Franja α L n) (h : Paralela L n (n+j)) (b : Rota L n (n+j))
    (t : j%6=4) : ∃s k v,s+k=L ∧ 0<k ∧ Vuelve raiz k v ∧ Separa s v := by
  obtain ⟨s,u,o,e⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : j≠0)
  have a : u%2=1 := Nat.odd_iff.mp o
  subst j
  obtain ⟨l,c,_⟩ := separa h a
  obtain ⟨v,g,z⟩ := desde_fin w h b l.le
  have r := fase_zona w l c
  have p : 0<s := by
    by_contra! d
    rw [show s=0 by omega,pow_zero,one_mul] at t
    omega
  have q : v.q=1 := by
    rw [z.2.2.1,potencia,igual le_rfl,Nat.sub_self,pow_zero]
  have f : v.d=3^peso s n*u := by
    rw [z.2.2.2,distancia,←z.2.2.1,q,one_mul,(alzar ..).1,Nat.add_sub_cancel_left]
  exact ⟨s,L-s,v,Nat.add_sub_of_le l.le,by omega,g,q,peso s n,u,
    ⟨p,a,t,f,zona r⟩,α,_,r,z.2.1⟩

end CodexBAvocetasLaAperturaSePuedeBuscarEnElPrimerDesacuerdo
#print axioms CodexBAvocetasLaAperturaSePuedeBuscarEnElPrimerDesacuerdo.aparece
