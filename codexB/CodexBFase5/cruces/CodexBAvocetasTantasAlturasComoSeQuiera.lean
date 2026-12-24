import CodexBAvocetasUnConjuntoDeAlturasCompatibles

/- Codex B · R1545 · Avocetas. Se pueden reunir arbitrariamente muchas alturas distintas en un intervalo multiplicativo de razón menor que cuatro tercios conservando todas las congruencias. -/
namespace CodexBAvocetasTantasAlturasComoSeQuiera
open Salidas (T iterar sumar)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima riesgos fuera)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas opuestos)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida antes pleno)
attribute [local irreducible] Reinicios.peso
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (corto cero)
open CodexBAvocetasLaFranjaQueExigeUnaSubidaMaxima (franja misma)
open CodexBAvocetasUnaFranjaInaccesibleDesdeMenores (no_llega)
open CodexBAvocetasNadieSeAdelantaDuranteLaSubida (libre)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open Filter Topology
variable {α β γ ε : ℝ}
open CodexBAvocetasDosRazonesCasiIguales (junta razon)
open CodexBAvocetasAjustarElPasoPorUnMultiplo (ajusta)
variable {P Q₀ : Finset ℕ}
open CodexBAvocetasLaDivisibilidadQueConservaCadaDescenso (periodo cumple conserva)
open CodexBAvocetasUnConjuntoDeAlturasCompatibles (valor Lista mueve cantidad sube agrega)

def Juntas (P : Finset ℕ) (K : ℕ) (α β : ℝ) :=
  0<α ∧ 3*β<4*α ∧ α<(3/2:ℝ)^K ∧ (3/2:ℝ)^K<β ∧ Lista P K α β

theorem otra (g : Juntas P K α β) :
    ∃Q : Finset ℕ,Q.card=P.card+1 ∧ ∃L α' β',Juntas Q L α' β' := by
  obtain ⟨p,q,l,u,v⟩ := g
  have a : 0<periodo K := by unfold periodo;positivity
  obtain ⟨t,b,s,_,f,w⟩ := ajusta a l u
  let x := periodo K*t
  have z : 0<x := by unfold x;positivity
  have y : (0:ℝ)<2^x := by positivity
  have r : 0∉mueve P x := by
    intro h
    obtain ⟨e,_,j⟩ := mem_image.mp h
    change e+x=0 at j
    omega
  refine ⟨insert 0 (mueve P x),by rw [card_insert_of_notMem r,cantidad],
    K+s,α*2^x,β*2^x,mul_pos p y,?_,f,w,agrega (sube v t (Nat.le_add_right K s)) f w⟩
  rw [←mul_assoc,←mul_assoc]
  exact mul_lt_mul_of_pos_right q y

theorem muchas (m : ℕ) : ∃P : Finset ℕ,P.card=m ∧ ∃K α β,Juntas P K α β := by
  induction m with
  | zero =>
    refine ⟨∅,rfl,0,9/10,11/10,?_⟩
    norm_num [Juntas,Lista]
  | succ m ih =>
    obtain ⟨P,t,K,α,β,v⟩ := ih
    obtain ⟨Q,h,g⟩ := otra v
    exact ⟨Q,h.trans (congrArg Nat.succ t),g⟩

end CodexBAvocetasTantasAlturasComoSeQuiera
#print axioms CodexBAvocetasTantasAlturasComoSeQuiera.otra
#print axioms CodexBAvocetasTantasAlturasComoSeQuiera.muchas
