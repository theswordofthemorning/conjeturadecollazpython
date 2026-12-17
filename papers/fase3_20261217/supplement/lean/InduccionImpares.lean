/- Un código preferido para cada terminal. Cada ruta de inducción
   termina en otro código preferido, estrictamente menor. -/
import IndiceTerminal
namespace InduccionImpares
open Salidas Copa VecinasPrefijo TerminalesHuella HuellaPrefijo RedHuellas IndiceTerminal

def codigo (l : Nat) := if l%9=2 then 2*(l/9)+1 else 2*l
def origen (v : Nat) :=
  if v%2=0 then 9*(v/2)+2 else 81*(v/2)+20

def Elegido (v : Nat) :=
  let k := v/2
  v=0 ∨ (v%2=0 ∧ k%9≠2 ∧ Clases k) ∨
  (v%2=1 ∧ (k%8=3 ∨ k%8=5 ∨ k%8=7))

theorem valor (l : Nat) : origen (codigo l)=9*l+2 := by
  unfold codigo origen
  split <;> split <;> omega

theorem unico {i j : Nat} (p : codigo i=codigo j) : i=j := by
  have := congrArg origen p
  rw [valor,valor] at this
  omega

theorem clasificacion (v : Nat) :
    Elegido v ↔ ∃ l, (l=0 ∨ Clases l) ∧ codigo l=v := by
  unfold Elegido Clases
  dsimp
  constructor
  · rintro (rfl|⟨p,q,r⟩|⟨p,r⟩)
    · exact ⟨0,Or.inl rfl,rfl⟩
    · exact ⟨v/2,Or.inr r,by unfold codigo; split <;> omega⟩
    exact ⟨9*(v/2)+2,by omega,by unfold codigo; split <;> omega⟩
  rintro ⟨l,h,rfl⟩
  unfold codigo
  split <;> omega

theorem impar {v : Nat} (u : Elegido v) (g : 0<v) : (v/2)%2=1 := by
  unfold Elegido Clases at u
  dsimp at u
  omega

theorem terminal {s : Nat} (u : 0<s) (t : Terminal s) :
    ∃ v, Elegido v ∧ Hoja (origen v) s := by
  obtain ⟨l,p⟩ := IndiceTerminal.existe u t
  have c : l=0 ∨ Clases l := by
    by_cases h : s=1
    · have := p.2.2
      exact Or.inl (by omega)
    exact Or.inr ((dominio _).mp ⟨s,by omega,p⟩)
  refine ⟨codigo l,(clasificacion _).mpr ⟨l,c,rfl⟩,?_⟩
  rw [valor]
  exact IndiceTerminal.contiene p

theorem todos : (∀ x, 0<x → Llega x) ↔ (∀ v, Elegido v → Llega (origen v)) := by
  constructor
  · exact fun p v _ => p _ (by unfold origen; split <;> omega)
  intro p x g
  obtain ⟨s,⟨i,a⟩,t⟩ := hay g
  obtain ⟨v,h,⟨j,b⟩,_⟩ := terminal (cota g a).1 t
  exact (mismo_fin (recorrer a)).mpr ((mismo_fin (recorrer b)).mp (p v h))

def Menor (v L H : Nat) :=
  ∃ w, w<v ∧ Elegido w ∧ Red L H (origen v) (origen w)

theorem criterio (L H : Nat → Nat) : (∀ x, 0<x → Llega x) ↔
    ∀ v, 0<v → Elegido v → ¬Menor v (L v) (H v) → Llega (origen v) := by
  rw [todos]
  constructor
  · exact fun p v _ e _ => p v e
  intro p v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro g
    by_cases b : v=0
    · subst v; exact ⟨1,rfl⟩
    by_cases w : Menor v (L v) (H v)
    · obtain ⟨j,h,o,y⟩ := w
      exact (mismo_fin (reunion y)).mpr (ih j h o)
    exact p v (by omega) g w

#print axioms unico
#print axioms clasificacion
#print axioms impar
#print axioms terminal
#print axioms todos
#print axioms criterio
end InduccionImpares
