import CodexBAvocetasElExponenteTernarioQuedaFijadoPorLaFechaDeDivergencia

/- Codex B · R2063 · Avocetas. La potencia de tres se recupera exactamente del desplazamiento. La potencia de dos puede tener a lo sumo dos exponentes consecutivos y sólo uno produce distancia cuatro módulo seis. -/
namespace CodexBAvocetasLaDistanciaEnLaPrimeraDiscrepanciaIdentificaElComienzo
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

def Clave (s m u D : ℕ) :=
  0<s ∧ u%2=1 ∧ (2^s*u)%6=4 ∧ D=3^m*u ∧ 4*2^s<3*3^m ∧ 3^m<3*2^s

theorem limpia (g : (2^s*u)%6=4) : u%3≠0 := by
  intro h
  have p : (2^s*u)%3=1 := by omega
  rw [Nat.mul_mod,h,mul_zero] at p
  omega

theorem tritos (d : 3^m*u=3^k*x) (b : u%3≠0) : k≤m := by
  by_contra! t
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le (show m+1≤k from t)
  rw [pow_add,pow_succ,mul_assoc,mul_assoc] at d
  have a := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^m) d
  rw [a] at b
  omega

theorem exponente (x : Clave s m u D) (y : Clave t k z D) : m=k ∧ u=z := by
  have e := x.2.2.2.1.symm.trans y.2.2.2.1
  have a := tritos e (limpia x.2.2.1)
  have b := tritos e.symm (limpia y.2.2.1)
  have f : m=k := by omega
  subst k
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^m) e⟩

theorem cerca (x : Clave s m u D) (y : Clave t m u D) : t≤s := by
  by_contra! h
  have a := x.2.2.2.2.2
  have b := y.2.2.2.2.1
  have p : t<s+2 := by
    by_contra! r
    have v := Nat.pow_le_pow_right (by decide : 0<2) r
    rw [pow_add] at v
    norm_num at v
    omega
  have z := y.2.2.1
  have f := x.2.2.1
  rw [show t=s+1 by omega,pow_succ,mul_comm _ 2,mul_assoc] at z
  omega

theorem fechas (x : Clave s m u D) (y : Clave t k z D) : s=t ∧ m=k ∧ u=z := by
  obtain ⟨rfl,rfl⟩ := exponente x y
  exact ⟨le_antisymm (cerca y x) (cerca x y),rfl,rfl⟩

end CodexBAvocetasLaDistanciaEnLaPrimeraDiscrepanciaIdentificaElComienzo
#print axioms CodexBAvocetasLaDistanciaEnLaPrimeraDiscrepanciaIdentificaElComienzo.limpia
#print axioms CodexBAvocetasLaDistanciaEnLaPrimeraDiscrepanciaIdentificaElComienzo.tritos
#print axioms CodexBAvocetasLaDistanciaEnLaPrimeraDiscrepanciaIdentificaElComienzo.exponente
#print axioms CodexBAvocetasLaDistanciaEnLaPrimeraDiscrepanciaIdentificaElComienzo.cerca
#print axioms CodexBAvocetasLaDistanciaEnLaPrimeraDiscrepanciaIdentificaElComienzo.fechas
