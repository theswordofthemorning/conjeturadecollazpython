/- Primera visita a una marca cuyo índice queda por encima del
   techo de activación. El evento se registra dos pasos antes. -/
import MaximoCiclo
namespace PrimeraMarca
open Salidas VecinasPrefijo TerminalesHuella TechoTerminal
variable {x y n M F : Nat}

def Evento (M x n : Nat) := M<24*n+17 ∧ T (T x)=27*n+20
def Limpio (M x : Nat) := ∀ k, ¬Evento M x k
def Primera (M x n : Nat) :=
  ∃ i, Evento M (iterar i x) n ∧ ∀ j, j<i → Limpio M (iterar j x)

theorem formas : Evento M x n ↔ M<24*n+17 ∧ (x=36*n+26 ∨ x=108*n+80) := by
  unfold Evento T
  repeat' first | omega | split

theorem inicio : Primera M x n ↔ Evento M x n ∨ (Limpio M x ∧ Primera M (T x) n) := by
  constructor
  · rintro ⟨_|i,h,p⟩
    · exact Or.inl h
    exact Or.inr ⟨p 0 (by omega),i,h,fun j b => p (j+1) (by omega)⟩
  rintro (h|⟨l,i,t,v⟩)
  · exact ⟨0,h,fun j h => by omega⟩
  refine ⟨i+1,t,?_⟩
  rintro (_|j) h
  · exact l
  exact v j (by omega)

theorem omitir (h : Limpio M x) : Primera M x n ↔ Primera M (T x) n := by
  rw [inicio,or_iff_right (h n),and_iff_right h]

theorem impar (h : x%2=1) : Limpio M x := by
  intro k p
  have := formas.mp p
  omega

theorem bajo (h : x≤M) : Limpio M x := by
  intro k p
  have := formas.mp p
  omega

theorem racha (f : FinImpar x F) : Primera M x n ↔ Primera M (F-1) n := by
  obtain ⟨r,t,h,o,rfl⟩ := f
  induction r generalizing x t with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at h ⊢
    rw [show t-1=x by omega]
  | succ r ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h ⊢
    rw [omitir (impar (by omega : x%2=1)),Nat.mul_left_comm 3]
    apply ih
    · rw [Nat.mul_left_comm]
      unfold T; split <;> omega
    omega

theorem triple (h : F%4=3) : Primera M (3*F-1) n ↔ Primera M (F-1) n := by
  have a (k : Nat) : Evento M (3*F-1) k ↔ Evento M (F-1) k := by
    rw [formas,formas]
    omega
  have q : Limpio M (3*F-1) ↔ Limpio M (F-1) := by
    unfold Limpio
    simp only [a]
  have g : Limpio M (T (3*F-1)) := by
    intro k p
    have b := formas.mp p
    unfold T at b
    split at b <;> omega
  have v : Limpio M (T (F-1)) := impar (by unfold T; split <;> omega)
  have e : T (T (3*F-1))=T (T (F-1)) := by
    unfold T; repeat' first | omega | split
  rw [inicio,inicio (x:=F-1),a,q,omitir g,omitir v,e]

theorem bajar (g : x≤M) (p : Baja x y) : Primera M x n ↔ Primera M y n := by
  rcases p with ⟨v,rfl⟩|⟨_,v,q⟩|⟨_,q⟩|⟨_,v,rfl,h⟩
  · rw [omitir (bajo g),show T x=x/2 by unfold T; split <;> omega]
  · have a : Limpio M (T x) := by
      intro k e
      have b := formas.mp e
      unfold T at b
      split at b <;> omega
    rw [omitir (bajo g),omitir a,show T (T x)=y by unfold T; split <;> split <;> omega]
  · rw [omitir (impar (by omega : y%2=1)),show T y=x by unfold T; split <;> omega]
  rw [show x=2*(x/2)+1 by omega] at h
  obtain ⟨G,f,o⟩ := InversaHuellas.mitad.mp h
  have e : FinImpar x (3*G) := by
    obtain ⟨r,t,l,u,rfl⟩ := f
    exact ⟨r+1,t,by rw [Nat.pow_succ',Nat.mul_assoc]; omega,u,
      by rw [Nat.pow_succ',Nat.mul_assoc]⟩
  rw [racha e,racha f,triple o]

theorem conserva (p : Red M x y) : Primera M x n ↔ Primera M y n := by
  induction p with
  | base => exact Iff.rfl
  | baja _ b r => exact bajar b r
  | vuelta _ ih => exact ih.symm
  | unir _ _ ih ij => exact ih.trans ij

end PrimeraMarca
#print axioms PrimeraMarca.formas
#print axioms PrimeraMarca.triple
#print axioms PrimeraMarca.conserva
