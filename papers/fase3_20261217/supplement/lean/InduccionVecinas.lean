/- Inducción simultánea por reuniones de las huellas. El plazo limita
   los dos prefijos de partida. -/
import HuellaPrefijo
namespace InduccionVecinas
open Salidas Copa RaicesGrafo FalloMenor HuellaPrefijo
open InduccionAisladas InyeccionRaices

def Doble (k H : Nat) := ¬Apoyada k H (9*k+2) ∧ ¬Apoyada k H (81*k+20)
def Completa (k H : Nat) :=
    (Apoyada k H (9*k+2) ∧ Apoyada k H (81*k+20)) ∨
    (Cruce H (9*k+2) (81*k+20) ∧ (Apoyada k H (9*k+2) ∨ Apoyada k H (81*k+20)))
def Deber (k H : Nat) :=
    (¬Cruce H (9*k+2) (81*k+20) →
     (¬Apoyada k H (9*k+2) ∨ ¬Apoyada k H (81*k+20)) → Bien k) ∧
    (Doble k H → Auxilio k)

theorem conserva {k H : Nat}
    (p : (Apoyo k H (9*k+2) ∧ Apoyo k H (81*k+20)) ∨
      (Directa k H ∧ (Apoyo k H (9*k+2) ∨ Apoyo k H (81*k+20)))) : Completa k H := by
  rcases p with ⟨a,b⟩|⟨d,a|a⟩
  · exact Or.inl ⟨incluye (.inl rfl) a,incluye (.inr rfl) b⟩
  · exact Or.inr ⟨directos d,Or.inl (incluye (.inl rfl) a)⟩
  exact Or.inr ⟨directos d,Or.inr (incluye (.inr rfl) a)⟩

theorem cubierta {k H : Nat} (p : Completa k H) : Deber k H := by
  rcases p with ⟨a,b⟩|⟨d,a|a⟩
  · exact ⟨fun _ e => False.elim (e.elim (· a) (· b)),fun z => False.elim (z.1 a)⟩
  · exact ⟨fun n => False.elim (n d),fun z => False.elim (z.1 a)⟩
  exact ⟨fun n => False.elim (n d),fun z => False.elim (z.2 a)⟩

theorem usar {k H a : Nat} (h : ∀ m, m<k → Ambos m) (p : Apoyada k H a) : Llega a := by
  obtain ⟨m,b,t,r,w⟩ := p
  apply (mismo_fin (encuentro w)).mpr
  rcases r with rfl|rfl
  · exact (h m t).1
  exact (h m t).2

theorem paso {k H : Nat} (h : ∀ m, m<k → Ambos m) (p : Deber k H) : Ambos k := by
  have bien : Bien k := by
    by_cases c : Cruce H (9*k+2) (81*k+20)
    · exact encuentro c
    by_cases a : Apoyada k H (9*k+2)
    · by_cases b : Apoyada k H (81*k+20)
      · exact juntar ⟨usar h a,usar h b⟩
      exact p.1 c (Or.inr b)
    exact p.1 c (Or.inl a)
  by_cases a : Apoyada k H (9*k+2)
  · exact ambos bien (Or.inl rfl) (usar h a)
  by_cases b : Apoyada k H (81*k+20)
  · exact ambos bien (Or.inr rfl) (usar h b)
  rcases p.2 ⟨a,b⟩ with rfl|⟨z,l,c|⟨J,c⟩⟩
  · exact ambos bien (Or.inl rfl) ⟨1,by decide⟩
  · have antes : Antes (9*k+2) := fun m u => juntar (h m (by omega))
    exact ambos bien l (FalloMenor.llega completa antes c)
  exact ambos bien l (InduccionAisladas.anterior h c)

theorem necesaria {k H : Nat} (p : Ambos k) : Deber k H := by
  refine ⟨fun _ _ => juntar p,fun _ => ?_⟩
  by_cases g : k=0
  · exact Or.inl g
  obtain ⟨i,e⟩ := p.1
  exact Or.inr ⟨_,Or.inl rfl,Or.inr ⟨i+1,0,2,i,1,by omega,Or.inl rfl,by omega,by omega,e⟩⟩

theorem reduccion (H : Nat → Nat) : UnaClase.Todas ↔ ∀ k, Deber k (H k) := by
  constructor
  · exact fun t k => necesaria ⟨t _ (by omega),t _ (by omega)⟩
  intro r
  have total (k : Nat) : Ambos k := by
    induction k using Nat.strongRecOn with
    | ind k ih => exact paso ih (r k)
  exact (cierre completa).mpr (fun k => Or.inl (juntar (total k)))

#print axioms conserva
#print axioms cubierta
#print axioms usar
#print axioms paso
#print axioms necesaria
#print axioms reduccion
end InduccionVecinas
