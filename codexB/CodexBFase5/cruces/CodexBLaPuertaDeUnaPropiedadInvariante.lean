import CodexBLosDosBordesDeLosBloquesCompletos

/- Codex B · R577. Cualquier distinción constante en cada órbita cambia en una candidata con franjas completas alrededor de sus escalas inferiores. -/
namespace CodexBLaPuertaDeUnaPropiedadInvariante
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
open CodexBElMargenQueSeMantieneAlDuplicar (Cerca Radio Local central arbol detiene segmento)
open Reinicios (peso alzar)
open CodexBLasRespuestasDesdeUnConjuntoDelPlano (traslada)
open CodexBElPrefijoQueAdmiteMultiplosDeTres (Sala todos_los_pisos)
open CodexBBloquesDeTresEnTodasLasEscalas (franjas margen)
open CodexBLosDosBordesDeLosBloquesCompletos (Galeria Puerta base avance)
open CodexBElFrenteConservaCadaClase (Conserva orbita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Halo (P : ℕ → Prop) (w r N R p : ℕ) :=
  Radio R (fun q=>Dentro r N q ∧ Galeria P w q) p

theorem transporta (f : Conserva P) (e : Identicos x y) : P x ↔ P y := by
  obtain ⟨i,j,t⟩ := (CodexBIdentidad.shortcut ..).mp e
  exact (orbita f i x).trans (by rw [t];exact (orbita f j y).symm)

theorem prepara (f : Conserva P) (a1 : 0<a) (a2 : P a) (v : 0<r) (w N R : ℕ) :
    ∃ p, Halo P w r N R p := by
  obtain ⟨p,c⟩ := margen a1 v (w+1) N R
  refine ⟨p,fun q t=>⟨(c q t).1,?_⟩⟩
  intro h u z l _
  exact (transporta f ((c q t).2 h u z l)).mp a2

theorem quiebra (f : Conserva P) (a1 : 0<a) (a2 : P a) (b1 : 0<b) (b2 : ¬P b)
    (v : 0<r) (w N R : ℕ) :
    ∃ p, Halo P w r N R p ∧ ∃ y, Puerta w p y ∧ ¬P y := by
  obtain ⟨p,c⟩ := prepara f a1 a2 v w N (2*R+1)
  obtain ⟨H,m⟩ := CodexBTodosLosColoresBajoCadaPrefijo.clase (inferior (central c).1 v) b1 0
  obtain ⟨x,e,_,z⟩ := m H le_rfl
  have t : ¬(Dentro r N x ∧ Galeria P w x) := by
    intro u
    exact b2 ((transporta f (z 0 le_rfl)).mpr (base u.2))
  obtain ⟨q,h,j,l,g⟩ := detiene c e t
  have u := central h
  refine ⟨q,h,?_⟩
  by_contra! no
  exact g ⟨hijo u.1 l,avance f u.2 no l⟩

theorem cambia (f : Conserva P) (a1 : 0<a) (a2 : P a) (b1 : 0<b) (b2 : ¬P b)
    (v : 0<r) (w N R : ℕ) :
    ∃ p, Halo (fun n=>¬P n) w r N R p ∧ ∃ y, Puerta w p y ∧ P y := by
  have t : Conserva (fun n=>¬P n) := fun n=>not_congr (f n)
  obtain ⟨p,h,y,u,l⟩ := quiebra t b1 b2 a1 (by exact not_not.mpr a2) v w N R
  exact ⟨p,h,y,u,not_not.mp l⟩

end CodexBLaPuertaDeUnaPropiedadInvariante
#print axioms CodexBLaPuertaDeUnaPropiedadInvariante.transporta
#print axioms CodexBLaPuertaDeUnaPropiedadInvariante.prepara
#print axioms CodexBLaPuertaDeUnaPropiedadInvariante.quiebra
#print axioms CodexBLaPuertaDeUnaPropiedadInvariante.cambia
