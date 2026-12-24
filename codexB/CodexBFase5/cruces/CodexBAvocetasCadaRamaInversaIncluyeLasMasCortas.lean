import CodexBAvocetasLaGuiaLeidaHaciaAtras

/- Codex B · R1883 · Avocetas. El extremo de la trayectoria admite a su vez todas las ramas más cortas y cubre la segunda mitad del certificado de los tritos. -/
namespace CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas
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
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior resta bajo orden perfil posible Extremo existe)

theorem desde (a : ∀i≤L,peso i x=perfil L i) (t : k≤L) (u : i≤k) :
    peso i (iterar (L-k) x)=perfil k i := by
  have e := suma (L-k) i x
  rw [a _ (by omega),a _ (by omega),perfil,perfil,
    show L-(L-k+i)=k-i by omega,show L-(L-k)=k by omega] at e
  have b := orden t
  have c := orden (by omega : k-i≤k)
  unfold perfil
  omega

theorem retrocede (h : Extremo L y) (t : k≤L) : Extremo k y := by
  obtain ⟨x,e,a⟩ := h
  exact ⟨iterar (L-k) x,by rw [←sumar,Nat.sub_add_cancel t,e],fun _ u=>desde a t u⟩

theorem inversa (h : Extremo L y) (t : k≤L) :
    ∃x,iterar k x=y ∧ peso k x=inferior k := by
  obtain ⟨x,e,v⟩ := retrocede h t
  exact ⟨x,e,by rw [v _ le_rfl,perfil,Nat.sub_self,show inferior 0=0 by decide +kernel,Nat.sub_zero]⟩

theorem preparados (a : Activa (i+1)) : minimo (i+1)=inferior i+1 := by
  rcases Nat.eq_zero_or_pos i with rfl|v
  · decide +kernel
  exact ((reloj v).mp a).trans (resta v)

theorem certificado (h : Extremo L y) (l : H≤L) (a : ¬Busca y 0 H) : Base y H := by
  refine ⟨a,fun i u v=>?_⟩
  obtain ⟨x,e,p⟩ := inversa h (show i≤L by omega)
  exact ⟨x,e,by rw [p,preparados v]⟩

end CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas
#print axioms CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas.desde
#print axioms CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas.retrocede
#print axioms CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas.inversa
#print axioms CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas.preparados
#print axioms CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas.certificado
