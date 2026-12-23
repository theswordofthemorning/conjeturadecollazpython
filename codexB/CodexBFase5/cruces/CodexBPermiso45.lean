import CodexBCortesCriticos
import CodexBRetrocesoDeUnaClase

/- Codex B · Se autoriza la fecha 45 viajero por viajero.
   Una regla puede omitir algunos relevos. Las componentes se
   describen por el primer corte que aún quede sin cubrir. -/
namespace CodexBPermiso45
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedPorPrimerCorte (sigue alcanza junto salida)
open CodexBRedConRelevos (grupo lleva coincide compara)
open CodexBCortesCriticos (critico)
open CodexBUmbralDeVentanas (despues)
open CodexBRetrocesoDeUnaClase (libre_iff)
open CodexBDosRelevos (cuarenta_y_cinco)
open CodexBMinimoDeDieciocho (exacta)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] T iterar QuinceMenos.pendientes

abbrev Permiso := ℕ → Prop
def regla (P : Permiso) (w i : ℕ) := i≤44 ∨ (i=45 ∧ P w)
def respalda (P : Permiso) (z : ℕ) := ∃ w, viajero w ∧ P w ∧ iterar 44 w=z
def bloqueado (P : Permiso) (z : ℕ) := critico z ∧ ¬respalda P z
def paso (P : Permiso) (z : ℕ) := ¬bloqueado P z
def suficiente (P : Permiso) := ∀ z, critico z → respalda P z

variable {P : Permiso} {w x y z i : ℕ}

theorem cubierto (p : viajero w) (a : regla P w i) : sigue (paso P) w i := by
  intro k h c
  have l : 44≤k := c.1.2 _ p _ rfl
  rcases a with b|⟨e,u⟩
  · omega
  exact c.2 ⟨w,p,u,by rw [show k=44 by omega]⟩

theorem conserva (g : grupo (regla P) x y) : junto (paso P) x y := by
  induction g with
  | rel _ _ h =>
    obtain ⟨p,q,i,j,a,b,e⟩ := h
    exact ⟨_,⟨i,cubierto p a,e⟩,j,cubierto q b,rfl⟩
  | refl => exact (CodexBRedPorPrimerCorte.equivalencia _).refl _
  | symm _ _ _ a => exact CodexBRedPorPrimerCorte.invierte a
  | trans _ _ _ _ _ a b => exact CodexBRedPorPrimerCorte.transitiva a b

theorem avanza (g : lleva (regla P) x z) (a : paso P z) (u : z%3≠0) :
    lleva (regla P) x (T z) := by
  obtain ⟨w,r,p,i,f,e⟩ := g
  have t : ∃ v, viajero v ∧ ∃ j, regla P v j ∧ regla P v (j+1) ∧ iterar j v=z := by
    by_cases c : critico z
    · obtain ⟨y,q,b,d⟩ := of_not_not (fun h=>a ⟨c,h⟩)
      exact ⟨y,q,44,Or.inl le_rfl,Or.inr ⟨rfl,b⟩,d⟩
    have l := mt (fun h=>show critico z from ⟨u,h⟩) c
    rw [libre_iff,not_not] at l
    obtain ⟨v,q,j,o,d⟩ := l
    exact ⟨v,q,j,Or.inl o.le,Or.inl o,d⟩
  obtain ⟨v,q,j,b,h,d⟩ := t
  have s : compara (regla P) w v := ⟨p,q,i,j,f,b,e.trans d.symm⟩
  exact ⟨v,.trans _ _ _ r (.rel _ _ s),q,j+1,h,by rw [sumar,d,iterar,iterar]⟩

theorem llega (p : viajero x) (a : sigue (paso P) x i) :
    lleva (regla P) x (iterar i x) := by
  induction i with
  | zero => exact ⟨x,.refl _,p,0,Or.inl (by decide),rfl⟩
  | succ i ih =>
    by_cases l : i=0
    · exact ⟨x,.refl _,p,i+1,Or.inl (by omega),rfl⟩
    rw [sumar,iterar,iterar]
    exact avanza (ih (CodexBRedPorPrimerCorte.quedan a (by omega))) (a i (by omega))
      (despues p (by omega))

theorem por_corte (p : viajero x) (q : viajero y) :
    grupo (regla P) x y ↔ junto (paso P) x y := by
  refine ⟨conserva,?_⟩
  rintro ⟨u,⟨i,h,rfl⟩,j,g,e⟩
  exact coincide (llega p h) (e ▸ llega q g)

theorem representa (c : critico z) : ∃ w, viajero w ∧ iterar 44 w=z := by
  obtain ⟨w,p,i,l,e⟩ := cuarenta_y_cinco z c.1
  have b : 44≤ i := c.2 w p _ e
  exact ⟨w,p,by rwa [show 44=i by omega]⟩

theorem termina (c : bloqueado P z) (p : viajero w) (f : iterar 44 w=z) :
    salida (paso P) w z :=
  ⟨⟨44,cubierto p (Or.inl le_rfl),f⟩,fun a=>a c⟩

theorem basta (s : suficiente P) : exacta (regla P) := by
  intro x y p q
  refine ⟨CodexBRedConRelevos.misma,?_⟩
  intro h
  have t : ∀ v i, sigue (paso P) v i := fun v _ j _ b=>b.2 (s _ b.1)
  obtain ⟨i,j,e⟩ := (CodexBIdentidad.shortcut _ _).mp h
  exact (por_corte p q).mpr ⟨_,⟨i,t _ _,e⟩,j,t _ _,rfl⟩

end CodexBPermiso45
#print axioms CodexBPermiso45.por_corte
#print axioms CodexBPermiso45.termina
#print axioms CodexBPermiso45.basta
