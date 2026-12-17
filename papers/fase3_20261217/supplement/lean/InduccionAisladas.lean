/- Reducción del paso a los lados sin contacto, con una obligación
   adicional para las parejas aisladas en ambos lados. -/
import InyeccionRaices

namespace InduccionAisladas
open Salidas Copa GrafoAnteriores RaicesGrafo InyeccionRaices FalloMenor

def Ambos (k : Nat) := Llega (9*k+2) ∧ Llega (81*k+20)
def Directa (k H : Nat) := ∃ i j, i≤H ∧ j≤H ∧ iterar i (9*k+2)=iterar j (81*k+20)
def Apoyo (k H a : Nat) := Contacto H k a ∨
    ∃ i, i≤H ∧ 0<iterar i a ∧ 12*(iterar i a+1)≤9*k+2
def Falta (k H : Nat) := ¬Apoyo k H (9*k+2) ∨ ¬Apoyo k H (81*k+20)
def Auxilio (k : Nat) := k=0 ∨ ∃ a, Lado k a ∧ (Bajo (9*k+2) a ∨ ∃ J, Contacto J k a)
def Tarea (k H : Nat) :=
  (¬Directa k H → Falta k H → Bien k) ∧ (Aislada H k → Alta k H k → Auxilio k)

theorem juntar {k : Nat} (p : Ambos k) : Bien k := by
  obtain ⟨⟨i,r⟩,⟨j,s⟩⟩ := p
  exact ⟨i,j,r.trans s.symm⟩

theorem anterior {k H a : Nat} (h : ∀ m, m<k → Ambos m)
    (c : Contacto H k a) : Llega a := by
  obtain ⟨m,b,i,j,t,u,_,_,v⟩ := c
  have e : Junta a b := ⟨i,j,v⟩
  apply (mismo_fin e).mpr
  rcases u with rfl|rfl
  · exact (h m t).1
  · exact (h m t).2

theorem ambos {k a : Nat} (p : Bien k) (q : Lado k a) (r : Llega a) : Ambos k := by
  rcases q with rfl|rfl
  · exact ⟨r,(mismo_fin p).mp r⟩
  · exact ⟨(mismo_fin p).mpr r,r⟩

theorem paso {k H : Nat} (h : ∀ m, m<k → Ambos m) (g : Tarea k H) : Ambos k := by
  have antes : Antes (9*k+2) := fun m u => juntar (h m (by omega))
  have porApoyo : ∀ a, Apoyo k H a → Llega a := by
    rintro a (c|⟨i,_,p,t⟩)
    · exact anterior h c
    · exact FalloMenor.llega completa antes ⟨i,p,t⟩
  have bien : Bien k := by
    by_cases f : Falta k H
    · by_cases d : Directa k H
      · obtain ⟨i,j,_,_,t⟩ := d
        exact ⟨i,j,t⟩
      exact g.1 d f
    exact juntar ⟨porApoyo _ (Classical.byContradiction (fun n => f (Or.inl n))),
      porApoyo _ (Classical.byContradiction (fun n => f (Or.inr n)))⟩
  have aux : Auxilio k := by
    apply Classical.byContradiction
    intro n
    apply n
    apply g.2
    · exact fun b v c => n (Or.inr ⟨b,v,Or.inr ⟨H,c⟩⟩)
    intro b v i _
    have pos : 0<iterar i b := by
      induction i with
      | zero =>
        change 0<b
        unfold Lado at v
        omega
      | succ i ih =>
        rw [sumar i 1]
        change 0<T (iterar i b)
        unfold T; split <;> omega
    exact Nat.lt_of_not_ge (fun c => n (Or.inr ⟨b,v,Or.inl ⟨i,pos,c⟩⟩))
  rcases aux with rfl|⟨a,t,u|⟨J,c⟩⟩
  · exact ambos bien (Or.inl rfl) ⟨1,by decide⟩
  · exact ambos bien t (FalloMenor.llega completa antes u)
  · exact ambos bien t (anterior h c)

theorem necesaria {k H : Nat} (p : Ambos k) : Tarea k H := by
  refine ⟨fun _ _ => juntar p,fun _ _ => ?_⟩
  by_cases g : k=0
  · exact Or.inl g
  obtain ⟨i,e⟩ := p.1
  refine Or.inr ⟨_,Or.inl rfl,Or.inr ⟨i,0,2,i,1,by omega,Or.inl rfl,
    Nat.le_refl _,?_,e⟩⟩
  cases i with
  | zero => change 9*k+2=1 at e; omega
  | succ i => omega

theorem reduccion (H : Nat → Nat) : UnaClase.Todas ↔ ∀ k, Tarea k (H k) := by
  constructor
  · exact fun t k => necesaria ⟨t _ (by omega),t _ (by omega)⟩
  intro r
  have total (k : Nat) : Ambos k := by
    induction k using Nat.strongRecOn with
    | ind k ih => exact paso ih (r k)
  exact (cierre completa).mpr (fun k => Or.inl (juntar (total k)))

#print axioms anterior
#print axioms paso
#print axioms necesaria
#print axioms reduccion
end InduccionAisladas
