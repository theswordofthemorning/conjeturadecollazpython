/- Dos recorridos hacia delante caracterizan una componente incluso si
   hay ciclos. El punto de encuentro no tiene que ser un sumidero. -/
import SumideroTerminal
import InduccionImpares
namespace EncuentroFlechas
open ComponenteTerminal SumideroTerminal RedHuellas InduccionImpares RaicesGrafo

def Juntas (L H : Nat) (e : Nat → Nat) (a b : Nat) :=
  ∃ p, Hacia L H e p a ∧ Hacia L H e p b

variable {L H a b c x y v : Nat} {e : Nat → Nat}

theorem seguir (h : Hacia L H e b a) (g : Hacia L H e c b) : Hacia L H e c a := by
  induction h with
  | fin => exact g
  | paso f _ ih => exact .paso f ih

theorem comparar (h : Hacia L H e b a) (g : Hacia L H e c a) :
    Hacia L H e c b ∨ Hacia L H e b c := by
  induction h with
  | fin => exact Or.inl g
  | paso f t ih =>
    cases g with
    | fin => exact Or.inr (.paso f t)
    | paso f' t' =>
      exact ih (by rwa [ComponenteTerminal.unica f f'])

theorem juntar (h : Juntas L H e a b) (g : Juntas L H e b c) : Juntas L H e a c := by
  obtain ⟨p,r,s⟩ := h
  obtain ⟨q,t,u⟩ := g
  rcases comparar s t with k|k
  · exact ⟨q,seguir r k,u⟩
  exact ⟨p,r,seguir u k⟩

theorem camino (h : Hacia L H e b a) : Misma L H e a b := by
  induction h with
  | fin => exact .igual _
  | paso f _ ih => exact .suma (.paso f) ih

theorem componente : Misma L H e a b ↔ Juntas L H e a b := by
  constructor
  · intro m
    induction m with
    | igual s => exact ⟨s,.fin,.fin⟩
    | paso f => exact ⟨_,.paso f .fin,.fin⟩
    | vuelta _ ih =>
      obtain ⟨p,r,s⟩ := ih
      exact ⟨p,s,r⟩
    | suma _ _ ih ij => exact juntar ih ij
  rintro ⟨_,r,s⟩
  exact .suma (camino r) (.vuelta (camino s))

theorem red (f : Selector e) (u : Admite L x) (w : Admite L y) :
    Red L H x y ↔ Juntas L H e (e x) (e y) :=
  (equivalencia f u w).trans componente

theorem cabe (p : v/2<L) : Admite L (origen v) := by
  refine ⟨v/2,p,?_⟩
  unfold origen
  split
  · exact Or.inl rfl
  exact Or.inr rfl

theorem menor (f : Selector e) (p : v/2<L) :
    Menor v L H ↔ ∃ u, u<v ∧ Elegido u ∧ Juntas L H e (e (origen v)) (e (origen u)) := by
  constructor <;> rintro ⟨u,d,k,q⟩
  · exact ⟨u,d,k,(red f (cabe p) (cabe (v:=u) (by omega))).mp q⟩
  exact ⟨u,d,k,(red f (cabe p) (cabe (v:=u) (by omega))).mpr q⟩

end EncuentroFlechas
#print axioms EncuentroFlechas.comparar
#print axioms EncuentroFlechas.componente
#print axioms EncuentroFlechas.red
#print axioms EncuentroFlechas.menor
