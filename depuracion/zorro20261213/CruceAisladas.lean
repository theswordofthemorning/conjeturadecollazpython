/- Diferencias exactas entre los dos criterios a un mismo plazo. -/
import InduccionAisladas
namespace CruceAisladas
open Salidas GrafoAnteriores RaicesGrafo CincoContactos InyeccionRaices InduccionAisladas

def Grafo (k H : Nat) := Conecta k H (9*k+2) (81*k+20) ∨ Dos k H
def Simultanea (k H : Nat) :=
  (Apoyo k H (9*k+2) ∧ Apoyo k H (81*k+20)) ∨
  (Directa k H ∧ (Apoyo k H (9*k+2) ∨ Apoyo k H (81*k+20)))
def Prefijo (a H z : Nat) := ∃ i, i≤H ∧ iterar i a=z

theorem separado {k H a b : Nat} (r : Lado k a) (s : Lado k b) (e : a≠b)
    (u : ¬Directa k H) (v : ¬Apoyo k H a) :
    ¬Conecta k H a b ∧ ¬Atendido k H a := by
  have fuera : ∀ m z, m≤k → Lado m z → (m<k ∨ z≠a) →
      ∀ j, j≤H → ¬Prefijo a H (iterar j z) := by
    rintro m z g t f j q ⟨i,p,w⟩
    by_cases h : m<k
    · exact v (Or.inl ⟨m,z,i,j,h,t,p,q,w⟩)
    have g1 : m=k := by omega
    subst m
    have g2 := f.resolve_left h
    apply u
    rcases r with rfl|rfl <;> rcases t with rfl|rfl
    · contradiction
    · exact ⟨i,j,p,q,w⟩
    · exact ⟨j,i,q,p,w.symm⟩
    · contradiction
  have inv : ∀ z w, Conecta k H z w → (Prefijo a H z ↔ Prefijo a H w) := by
    intro z w c
    induction c with
    | @tramo m i b g q t =>
      by_cases h : b=a
      · subst b
        exact iff_of_true ⟨0,Nat.zero_le H,rfl⟩ ⟨i,q,rfl⟩
      have f := fuera m b g t (Or.inr h)
      exact iff_of_false (f 0 (Nat.zero_le H)) (f i q)
    | @previo m g =>
      have f := fuera m _ (Nat.le_of_lt g) (Or.inl rfl) (Or.inl g)
      have t := fuera m _ (Nat.le_of_lt g) (Or.inr rfl) (Or.inl g)
      exact iff_of_false (f 0 (Nat.zero_le H)) (t 0 (Nat.zero_le H))
    | invertir _ ih => exact ih.symm
    | sumar _ _ ih ij => exact ih.trans ij
  have propio : Prefijo a H a := ⟨0,Nat.zero_le H,rfl⟩
  refine ⟨fun c => fuera k b (Nat.le_refl _) s (Or.inr (Ne.symm e)) 0 (Nat.zero_le H)
    ((inv _ _ c).mp propio),?_⟩
  rintro (t|⟨z,c,g,q⟩)
  · exact v (Or.inl t)
  obtain ⟨i,p,rfl⟩ := (inv _ _ c).mp propio
  exact v (Or.inr ⟨i,p,g,q⟩)

theorem directo {k H : Nat} (p : Directa k H) : Conecta k H (9*k+2) (81*k+20) := by
  obtain ⟨i,j,g,h,e⟩ := p
  exact acceso ⟨k,Nat.le_refl _,Or.inl rfl⟩ ⟨k,Nat.le_refl _,Or.inr rfl⟩ g h e

theorem atender {k H a : Nat} (p : Lado k a) (s : Apoyo k H a) : Atendido k H a := by
  rcases s with t|⟨i,g,q,u⟩
  · exact Or.inl t
  exact Or.inr (bajo ⟨k,Nat.le_refl _,p⟩ g q u)

theorem ganancias (k H : Nat) : Simultanea k H ∧ ¬Grafo k H ↔ Falla k H := by
  constructor
  · rintro ⟨(⟨x,y⟩|⟨t,_⟩),u⟩
    · exact ⟨atender (Or.inl rfl) x,atender (Or.inr rfl) y,
        fun g => u (Or.inl g),fun g => u (Or.inr g)⟩
    exact False.elim (u (Or.inl (directo t)))
  rintro ⟨x,y,p,q⟩
  have f : ¬Directa k H := fun t => p (directo t)
  refine ⟨Or.inl ⟨?_,?_⟩,fun g => g.elim p q⟩
  · exact Classical.byContradiction (fun s =>
      (separado (Or.inl rfl) (Or.inr rfl) (by omega) f s).2 x)
  · exact Classical.byContradiction (fun s =>
      (separado (Or.inr rfl) (Or.inl rfl) (by omega) f s).2 y)

theorem costes (k H : Nat) : Grafo k H ∧ ¬Simultanea k H ↔
    Directa k H ∧ ¬Apoyo k H (9*k+2) ∧ ¬Apoyo k H (81*k+20) := by
  constructor
  · rintro ⟨g,f⟩
    have t : Directa k H := by
      apply Classical.byContradiction
      intro u
      apply f
      left
      constructor
      · apply Classical.byContradiction
        intro v
        have z := separado (Or.inl rfl) (Or.inr rfl) (by omega) u v
        exact g.elim z.1 (fun q => z.2 (Or.inr q.1))
      · apply Classical.byContradiction
        intro v
        have z := separado (Or.inr rfl) (Or.inl rfl) (by omega) u v
        exact g.elim (fun c => z.1 c.invertir) (fun q => z.2 (Or.inr q.2))
    exact ⟨t,fun x => f (Or.inr ⟨t,Or.inl x⟩),fun y => f (Or.inr ⟨t,Or.inr y⟩)⟩
  rintro ⟨t,x,y⟩
  exact ⟨Or.inl (directo t),fun g => g.elim (fun e => x e.1) (fun e => e.2.elim x y)⟩

theorem suficiencia {k H : Nat} (h : ∀ m, m<k → Ambos m) (s : Simultanea k H) : Ambos k := by
  apply InduccionAisladas.paso (H:=H) h
  constructor
  · intro d f
    rcases s with ⟨x,y⟩|⟨t,_⟩
    · exact False.elim (f.elim (fun n => n x) (fun n => n y))
    exact False.elim (d t)
  intro r t
  have a : ∀ b, Lado k b → ¬Apoyo k H b := by
    rintro b g (p|⟨i,e,_,q⟩)
    · exact r b g p
    exact Nat.not_le_of_gt (t b g i e) q
  rcases s with ⟨x,_⟩|⟨_,x|y⟩
  · exact False.elim (a _ (Or.inl rfl) x)
  · exact False.elim (a _ (Or.inl rfl) x)
  exact False.elim (a _ (Or.inr rfl) y)

#print axioms suficiencia
#print axioms separado
#print axioms ganancias
#print axioms costes
end CruceAisladas
