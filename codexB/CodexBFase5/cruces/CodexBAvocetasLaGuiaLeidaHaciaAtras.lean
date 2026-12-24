import CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes

/- Codex B · R1882 · Avocetas. Los pesos máximos que no superan a la potencia de dos se pueden realizar todos a la vez al leer una trayectoria desde el destino. -/
namespace CodexBAvocetasLaGuiaLeidaHaciaAtras
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa estricto distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango positiva)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica cambia diferente)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa iguala fase_mayor)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo ultima le_ultima activa_ultima)
open CodexBAvocetasElPrimerRivalDelPropioDestino (estricta real_cero)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (Base)
open CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero (turno)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun)
open CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes (periodo minimo_periodo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}

def inferior (i : ℕ) := minimo i-1

theorem resta (a : 0< i) : minimo i=inferior i+1 := by
  have h := monotono (show 1≤ i by omega)
  rw [show minimo 1=1 by decide +kernel] at h
  unfold inferior
  omega

theorem bajo (i : ℕ) : 3^inferior i≤2^i ∧ 2^i<3^(inferior i+1) := by
  rcases Nat.eq_zero_or_pos i with rfl|a
  · decide +kernel
  have h := estricto i
  rw [resta a,pow_succ] at h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  exact ⟨by omega,by rw [←resta a];exact (piso _).lt_of_ne (distinta j _)⟩

theorem orden (a : i≤j) : inferior i≤ inferior j :=
  Nat.sub_le_sub_right (monotono a) _

def perfil (L i : ℕ) := inferior L-inferior (L-i)

theorem posible (L : ℕ) : Posible (perfil L) L := by
  refine ⟨by simp [perfil],fun i t=>?_⟩
  have r := siguiente (L-(i+1))
  rw [show L-(i+1)+1=L-i by omega] at r
  unfold perfil inferior
  omega

def Extremo (L y : ℕ) := ∃x,iterar L x=y ∧ ∀i≤L,peso i x=perfil L i

theorem existe (L : ℕ) : ∃y,Extremo L y := by
  obtain ⟨x,_,t⟩ := realiza (posible L)
  exact ⟨_,x,rfl,t⟩

end CodexBAvocetasLaGuiaLeidaHaciaAtras
#print axioms CodexBAvocetasLaGuiaLeidaHaciaAtras.resta
#print axioms CodexBAvocetasLaGuiaLeidaHaciaAtras.bajo
#print axioms CodexBAvocetasLaGuiaLeidaHaciaAtras.orden
#print axioms CodexBAvocetasLaGuiaLeidaHaciaAtras.posible
#print axioms CodexBAvocetasLaGuiaLeidaHaciaAtras.existe
