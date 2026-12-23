import CodexBUnoOInfinitos

/- Codex B · Principio de Omar. Antes de pedir una lista finita
   se puede cambiar de representante por igualdad identitaria.
   Un radio sirve para la clase si al menos uno de sus viajeros
   resulta identificado en ese radio. -/
namespace CodexBRepresentantesFinitos
open CodexBEncuentroDieciseis (viajero grande)
open CodexBUmbralExacto (representante)
open CodexBOrdenDeLaBola (alta)
open CodexBDicotomiaDeLaBola (necesario)
open CodexBOrdenDelMapa (limite)
open CodexBRedEnUno (radio)
open CodexBLeeElCentro (minimo)
open CodexBUnoOInfinitos (despues)
open IgualdadIdentitaria Hienas
open scoped Classical
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z R S B : ℕ}
set_option maxHeartbeats 1400000

def Lista (R y : ℕ) := viajero y ∧ minimo y≤R
def Representa (R x : ℕ) := ∃ y, Lista R y ∧ Identicos x y
def Cubre (R : ℕ) := ∀ x, 0<x → Representa R x
def Finitas := ∃ B, ∀ x, 0<x → ∃ y, 0<y ∧ y≤B ∧ Identicos x y
def Baja (R : ℕ) := ∀ x, viajero x → R<minimo x →
    ∃ y, viajero y ∧ Identicos x y ∧ minimo y<minimo x

theorem positiva (g : viajero y) : 0<y := by have := grande g;omega

theorem acota (t : Lista R y) : y<limite (radio R) :=
  lt_of_not_ge (fun l=>necesario t.1 ((despues t.1).mp t.2) (alta l))

theorem finita (R : ℕ) : Set.Finite {y | Lista R y} :=
  (Set.finite_Iio (limite (radio R))).subset fun _ e=>acota e

theorem sube (p : Representa R x) (h : R≤S) : Representa S x := by
  obtain ⟨y,⟨e,l⟩,u⟩ := p
  exact ⟨y,⟨e,l.trans h⟩,u⟩

theorem transporta (g : Identicos x y) (p : Representa R y) : Representa R x := by
  obtain ⟨z,t,h⟩ := p
  exact ⟨z,t,identicos_trans g h⟩

theorem individual (p : 0<x) : ∃ R, Representa R x := by
  obtain ⟨y,g,h⟩ := representante p
  exact ⟨minimo y,y,⟨g,le_rfl⟩,h⟩

noncomputable def primero (x : ℕ) := if p : 0<x then Nat.find (individual p) else 0

theorem minimo_clase (p : 0<x) : primero x≤R ↔ Representa R x := by
  rw [primero,dite_eq_left p]
  exact ⟨sube (Nat.find_spec (individual p)),Nat.find_min' (individual p)⟩

theorem realiza (p : 0<x) : ∃ y, viajero y ∧ Identicos x y ∧ minimo y=primero x := by
  obtain ⟨y,⟨h,v⟩,f⟩ := (minimo_clase p).mp (le_refl _)
  have u := (minimo_clase p).mpr (show Representa (minimo y) x from ⟨y,⟨h,le_rfl⟩,f⟩)
  exact ⟨y,h,f,le_antisymm v u⟩

theorem invariante (p : 0<x) (q : 0<y) (g : Identicos x y) : primero x=primero y :=
  le_antisymm ((minimo_clase p).mpr (transporta g ((minimo_clase q).mp le_rfl)))
    ((minimo_clase q).mpr (transporta (identicos_symm g) ((minimo_clase p).mp le_rfl)))

theorem tramo (B : ℕ) : ∃ R, ∀ y, 0<y → y≤B → Representa R y := by
  induction B with
  | zero => exact ⟨0,fun y p l=>by omega⟩
  | succ b ih =>
    obtain ⟨R,h⟩ := ih
    obtain ⟨S,t⟩ := individual (by omega : 0<b+1)
    refine ⟨max R S,fun y p l=>?_⟩
    rcases lt_or_eq_of_le l with f|rfl
    · exact sube (h y p (by omega)) (le_max_left _ _)
    exact sube t (le_max_right _ _)

theorem finitud : Finitas ↔ ∃ R, Cubre R := by
  constructor
  · rintro ⟨B,f⟩
    obtain ⟨R,h⟩ := tramo B
    refine ⟨R,fun x p=>?_⟩
    obtain ⟨y,q,l,g⟩ := f x p
    exact transporta g (h y q l)
  rintro ⟨R,f⟩
  refine ⟨limite (radio R),fun x p=>?_⟩
  obtain ⟨y,t,g⟩ := f x p
  exact ⟨y,positiva t.1,(acota t).le,g⟩

theorem descenso : Cubre R ↔ Baja R := by
  constructor
  · intro h x g l
    obtain ⟨y,t,f⟩ := h x (positiva g)
    exact ⟨y,t.1,f,t.2.trans_lt l⟩
  intro h x p
  obtain ⟨y,t,g,e⟩ := realiza p
  apply (minimo_clase p).mp
  by_contra! l
  obtain ⟨z,u,v,w⟩ := h y t (by omega)
  have := (minimo_clase p).mpr (show Representa (minimo z) x from
    ⟨z,⟨u,le_rfl⟩,identicos_trans g v⟩)
  omega

theorem decision (h : Cubre R) : Collatz ↔ ∀ y, Lista R y → Identicos y 1 := by
  constructor
  · exact fun c y t=>(llega_a_1_iff _).mp (c y (positiva t.1))
  intro g x p
  obtain ⟨y,t,v⟩ := h x p
  exact (llega_a_1_iff _).mpr (identicos_trans v (g y t))

end CodexBRepresentantesFinitos
#print axioms CodexBRepresentantesFinitos.finita
#print axioms CodexBRepresentantesFinitos.individual
#print axioms CodexBRepresentantesFinitos.realiza
#print axioms CodexBRepresentantesFinitos.invariante
#print axioms CodexBRepresentantesFinitos.finitud
#print axioms CodexBRepresentantesFinitos.descenso
#print axioms CodexBRepresentantesFinitos.decision
