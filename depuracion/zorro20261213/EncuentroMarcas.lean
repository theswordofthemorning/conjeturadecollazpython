/- Dos prefijos orientados bastan para certificar un descenso.
   El extremo común no tiene que ser un sumidero. -/
import CadenaMarcas
import PendienteInterior
namespace EncuentroMarcas
open Salidas Copa InduccionImpares FuenteTerminal ComponenteTerminal
open SumideroTerminal RedHuellas

variable {L H x y s t v : Nat} {e : Nat → Nat}

def Cruzan (L H : Nat) (e : Nat → Nat) (a b : Nat) :=
  ∃ u, Hacia L H e u a ∧ Hacia L H e u b

theorem constante (a : Nat) : Respeta L H e (Cruzan L H e a) := by
  intro b c f
  constructor
  · rintro ⟨u,p,q⟩
    cases q with
    | fin =>
      have seguir {j : Nat} (k : Hacia L H e b j) : Hacia L H e c j := by
        induction k with
        | fin => exact .paso f .fin
        | paso h _ ih => exact .paso h ih
      exact ⟨c,seguir p,.fin⟩
    | paso g r =>
      rw [ComponenteTerminal.unica f g]
      exact ⟨u,p,r⟩
  rintro ⟨u,p,q⟩
  exact ⟨u,p,.paso f q⟩

theorem exacto (f : Selector e) (a : Admite L x) (b : Admite L y) :
    Red L H x y ↔ Cruzan L H e (e x) (e y) := by
  constructor
  · intro r
    exact (red f (constante (e x)) r).mp ⟨_,.fin,.fin⟩
  rintro ⟨u,p,q⟩
  have inicial {z : Nat} (g : Admite L z) : Red L H z (e z) := by
    obtain ⟨k,d,w⟩ := g
    exact .hoja d w ⟨0,Nat.zero_le _,f _ (positivoLado w)⟩
  exact .unir (ruta f p (inicial a)) (.vuelta (ruta f q (inicial b)))

inductive Tramo (e : Nat → Nat) (u : Nat) : Nat → List Nat → Prop where
  | fin : Tramo e u u []
  | paso {n j : Nat} {l : List Nat} : Fuente n j → Tramo e u (e (18*n+13)) l →
      Tramo e u j ((24*n+17)::l)

theorem prefijo : Hacia L H e t s ↔
    ∃ l, Tramo e t s l ∧ ∀ c ∈ l, Usado L H c := by
  constructor
  · intro r
    induction r with
    | fin => exact ⟨[],.fin,by simp⟩
    | paso h _ ih =>
      obtain ⟨n,a,b,rfl⟩ := h
      obtain ⟨l,p,q⟩ := ih
      exact ⟨_,.paso b p,List.forall_mem_cons.mpr ⟨a,q⟩⟩
  rintro ⟨l,p,q⟩
  induction p with
  | fin => exact .fin
  | paso h _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp q
    exact .paso ⟨_,a,h,rfl⟩ (ih b)

theorem admitido (d : v<2*L) : Admite L (origen v) := by
  refine ⟨v/2,by omega,?_⟩
  unfold origen
  split
  · exact .inl rfl
  exact .inr rfl

theorem descenso (f : Selector e) (d : v<2*L) :
    Menor v L H ↔ ∃ w, w<v ∧ Elegido w ∧ Cruzan L H e (e (origen v)) (e (origen w)) := by
  constructor
  · rintro ⟨w,u,r,h⟩
    exact ⟨w,u,r,(exacto f (admitido d) (admitido (by omega))).mp h⟩
  rintro ⟨w,u,r,h⟩
  exact ⟨w,u,r,(exacto f (admitido d) (admitido (by omega))).mpr h⟩

theorem ultimo (falta : ¬Red L H (origen v) 1)
    (anteriores : ∀ w, w<v → Elegido w → Red L H (origen w) 1) : ¬Menor v L H := by
  rintro ⟨w,u,r,h⟩
  exact falta (.unir h (anteriores w u r))

end EncuentroMarcas
#print axioms EncuentroMarcas.constante
#print axioms EncuentroMarcas.exacto
#print axioms EncuentroMarcas.prefijo
#print axioms EncuentroMarcas.descenso
#print axioms EncuentroMarcas.ultimo
