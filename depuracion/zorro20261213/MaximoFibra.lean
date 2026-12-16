/- Se desempata por el valor inicial entre conjuntos de hojas iguales.
   La cota afecta a los lados admitidos, no al índice de regreso. -/
import EscalaTotal
namespace MaximoFibra
open ComponenteTerminal TerminalesHuella RetornoElegido

def Fibra (L j x : Nat) :=
  Admite L x ∧ ∃ l t, x=9*l+2 ∧ Primero l j t

def Cubre (H x y : Nat) := ∀ s, Hojas H y s → Hojas H x s

def Mayor (H x y : Nat) := Cubre H x y ∧ (Cubre H y x → x≤y)

def Maximo (L H j x : Nat) :=
  Fibra L j x ∧ ∀ y, Fibra L j y → Mayor H x y

variable {L H x y z j n : Nat}

theorem clasificar (u : Admite L x) : ∃ j, Fibra L j x := by
  obtain ⟨l,e⟩ : ∃ l, x=9*l+2 := by
    obtain ⟨k,_,h|h⟩ := u
    · exact ⟨_,h⟩
    exact ⟨9*k+2,by omega⟩
  obtain ⟨j,_,_,_,_,g,v⟩ := RegresoTotal.total l
  exact ⟨j,u,_,_,e,RegresoTotal.fecha g v⟩

theorem comparar (u : Fibra L j x) (v : Fibra L j y) :
    Mayor H x y ∨ Mayor H y x := by
  obtain ⟨l,t,rfl,g⟩ := u.2
  obtain ⟨i,d,rfl,f⟩ := v.2
  rcases EscalaTotal.cadena f g H H with h|h
  · by_cases q : Cubre H (9*i+2) (9*l+2)
    · rcases Nat.le_total (9*l+2) (9*i+2) with k|k
      · exact Or.inl ⟨h,fun _ => k⟩
      exact Or.inr ⟨q,fun _ => k⟩
    exact Or.inl ⟨h,fun w => (q w).elim⟩
  by_cases q : Cubre H (9*l+2) (9*i+2)
  · rcases Nat.le_total (9*l+2) (9*i+2) with k|k
    · exact Or.inl ⟨q,fun _ => k⟩
    exact Or.inr ⟨h,fun _ => k⟩
  exact Or.inr ⟨h,fun w => (q w).elim⟩

theorem trans (u : Mayor H x y) (v : Mayor H y z) : Mayor H x z := by
  refine ⟨fun s k => u.1 s (v.1 s k),fun w => ?_⟩
  exact Nat.le_trans (u.2 (fun s k => v.1 s (w s k))) (v.2 (fun s k => w s (u.1 s k)))

theorem acotado (u : Fibra L j x) (H n : Nat) :
    ∃ y, Fibra L j y ∧ ∀ z, z<n → Fibra L j z → Mayor H y z := by
  induction n with
  | zero => exact ⟨x,u,fun z h => by omega⟩
  | succ n ih =>
    obtain ⟨y,v,g⟩ := ih
    by_cases a : Fibra L j n
    · rcases comparar (H:=H) v a with h|h
      · refine ⟨y,v,fun z k q => ?_⟩
        by_cases b : z=n
        · rwa [b]
        exact g z (by omega) q
      refine ⟨n,a,fun z k q => ?_⟩
      by_cases b : z=n
      · rw [b]
        exact ⟨fun _ m => m,fun _ => Nat.le_refl _⟩
      exact trans h (g z (by omega) q)
    refine ⟨y,v,fun z k q => g z ?_ q⟩
    have : z≠n := fun h => a (h ▸ q)
    omega

theorem existe (u : Fibra L j x) (H : Nat) : ∃ y, Maximo L H j y := by
  obtain ⟨y,v,g⟩ := acotado u H (81*L+21)
  refine ⟨y,v,fun z q => g z ?_ q⟩
  obtain ⟨k,h,a|a⟩ := q.1 <;> omega

theorem unico (u : Maximo L H j x) (v : Maximo L H j y) : x=y := by
  have p := u.2 y v.1
  have q := v.2 x u.1
  exact Nat.le_antisymm (p.2 q.1) (q.2 p.1)

end MaximoFibra
#print axioms MaximoFibra.clasificar
#print axioms MaximoFibra.existe
#print axioms MaximoFibra.unico
