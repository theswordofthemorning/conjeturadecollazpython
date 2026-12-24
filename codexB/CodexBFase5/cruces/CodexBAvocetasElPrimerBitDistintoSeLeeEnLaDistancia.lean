import CodexBAvocetasElTiempoYLaAlturaDeLaUltimaVisitaGrande

/- Codex B · R2060 · Avocetas. La primera discrepancia de las dos paridades sucede en la valoración binaria de la distancia. Llegan a ese paso con pesos iguales y una separación que ya es impar. -/
namespace CodexBAvocetasElPrimerBitDistintoSeLeeEnLaDistancia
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

theorem igual (d : i≤s) : peso i (n+2^s*u)=peso i n := by
  rw [←Nat.add_sub_of_le d,pow_add,mul_assoc]
  exact (alzar i n (2^(s-i)*u)).2

theorem distancia_hasta (d : i≤s) :
    iterar i (n+2^s*u)=iterar i n+3^peso i n*(2^(s-i)*u) := by
  conv => lhs;rw [←Nat.add_sub_of_le d,pow_add,mul_assoc]
  exact (alzar i n (2^(s-i)*u)).1

theorem separa (g : Paralela L n (n+2^s*u)) (b : u%2=1) :
    s<L ∧ iterar s n%2=0 ∧ iterar s (n+2^s*u)%2=1 := by
  have l : s<L := by
    by_contra! z
    have t : 0<u := by omega
    have p : 0<3^peso L n*(2^(s-L)*u) := by positivity
    have e := g.1
    rw [distancia_hasta z] at e
    omega
  have a := g.2.2 (s+1) l
  rw [partes,partes,igual le_rfl] at a
  have e := congrArg (fun z=>z%2) (alzar s n u).1
  rw [Nat.add_mod,Nat.mul_mod,impar,b] at e
  omega

end CodexBAvocetasElPrimerBitDistintoSeLeeEnLaDistancia
#print axioms CodexBAvocetasElPrimerBitDistintoSeLeeEnLaDistancia.igual
#print axioms CodexBAvocetasElPrimerBitDistintoSeLeeEnLaDistancia.distancia_hasta
#print axioms CodexBAvocetasElPrimerBitDistintoSeLeeEnLaDistancia.separa
