import CodexBTodaEntradaAUnaEsUnaUveReal

/- Codex B · R572. Una regla de radio R sobre los dos hijos transporta un intervalo de radio 2R+1 a cualquier profundidad. -/
namespace CodexBElMargenQueSeMantieneAlDuplicar
open Finset
open Salidas (T iterar sumar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBLosPisosDelFrenteTernario (piso tabla forma altura pertenece_tabla tamano)
open CodexBCadaCandidataTieneOrigenUnico (centro normal pertenece_centro mismo_centro)
open CodexBPonerCualquierPrefijoSobreElPlano (coloca normaliza cero positivo)
open CodexBLasRespuestasDesdeUnConjuntoDelPlano (Punto Valido Acepta Cubre ambas valido rama miembros dos_ramas)
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana)
open CodexBTodoConjuntoFinitoCoincideBajoCadaPrefijo (muchos semilla falla todos)
open CodexBUnaListaFinitaYUnaSolaImplicacion (Dentro inferior hijo padre)
open CodexBLaPrimeraEntradaDesdeFueraDeUnaClase (Fuera avanza)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBLaFronteraDeTodasLasAlturasSonLasUves (Borde valida hay exacta)
open CodexBTodaEntradaAUnaEsUnaUveReal (genuina real)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Cerca (R p q : ℕ) := p≤q+R ∧ q≤p+R
def Radio (R : ℕ) (P : ℕ → Prop) (p : ℕ) := ∀ q, Cerca R p q → P q
def Local (R : ℕ) (P : ℕ → Prop) := ∀ p, Radio R P p → ∀ b<2, P (2*p+b)

theorem central (h : Radio R P p) : P p := h p (by unfold Cerca;omega)

theorem mueve (h : Local R P) (t : Radio (2*R+1) P p) (v : b<2) :
    Radio (2*R+1) P (2*p+b) := by
  intro x u
  have q : Radio R P (x/2) := by
    intro y s
    exact t y (by unfold Cerca at *;omega)
  have c := h _ q (x%2) (by omega)
  rwa [show 2*(x/2)+x%2=x by omega] at c

theorem arbol (h : Local R P) (t : Radio (2*R+1) P p) (v : Ventana p k x) :
    Radio (2*R+1) P x := by
  induction k generalizing x with
  | zero =>
    simp only [Ventana,pow_zero,one_mul] at v
    rwa [show x=p by omega]
  | succ k ih =>
    obtain ⟨y,l,b,w,rfl⟩ := padre v
    exact mueve h (ih l) w

theorem detiene (t : Radio (2*R+1) P p) (v : Ventana p k x) (b : ¬P x) :
    ∃ q, Radio R P q ∧ ∃ j<2, ¬P (2*q+j) := by
  have h : ¬Local R P := fun a=>b (central (arbol a t v))
  unfold Local at h
  push Not at h
  exact h

theorem segmento (t : Ventana r d p) (u : Ventana r d (p+2*R))
    (v : N≤d) (f : ∀ i≤2*R, P (p+i)) :
    Radio R (fun y=>Dentro r N y ∧ P y) (p+R) := by
  intro y h
  unfold Cerca at h
  refine ⟨⟨d,v,by unfold Ventana at *;omega⟩,?_⟩
  have e := f (y-p) (by omega)
  rwa [show p+(y-p)=y by omega] at e

end CodexBElMargenQueSeMantieneAlDuplicar
#print axioms CodexBElMargenQueSeMantieneAlDuplicar.central
#print axioms CodexBElMargenQueSeMantieneAlDuplicar.mueve
#print axioms CodexBElMargenQueSeMantieneAlDuplicar.arbol
#print axioms CodexBElMargenQueSeMantieneAlDuplicar.detiene
#print axioms CodexBElMargenQueSeMantieneAlDuplicar.segmento
