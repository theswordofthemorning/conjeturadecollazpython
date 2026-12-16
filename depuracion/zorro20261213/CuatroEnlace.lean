/- Llegar a un inicio de índice anterior sin apoyo por huellas
   requiere cuatro pasos adicionales y fuerza una paridad al borde. -/
import PuertosHuella
namespace CuatroEnlace
open Salidas VecinasPrefijo HuellaPrefijo RaicesGrafo PuertosHuella

theorem uno (z : Nat) : Desde z (T z) := by
  by_cases q : z%2=0
  · exact bajar (Or.inl ⟨q,by unfold T; rw [if_pos q]⟩) (base _)
  exact ⟨0,z,.fin _,Or.inr (Or.inl ⟨by omega,rfl⟩)⟩

theorem par {z : Nat} (p : T (T z)%9=2) : z%2=0 := by
  unfold T at p
  split at p <;> split at p <;> omega

theorem dos {z : Nat} (p : T (T z)%9=2) : Desde z (T (T z)) := by
  have q := par p
  exact bajar (Or.inl ⟨q,by unfold T; rw [if_pos q]⟩) (uno _)

theorem doble {z : Nat} (h : 1<z) (e : z%4=1) : Baja z (T (T z)) := by
  exact Or.inr (Or.inl ⟨h,e,by unfold T; split <;> split <;> omega⟩)

theorem tres {z : Nat} (p : T (T (T z))%9=2) : Desde z (T (T (T z))) := by
  have q := par p
  by_cases h : z%2=0
  · exact bajar (Or.inl ⟨h,by unfold T; rw [if_pos h]⟩) (dos p)
  by_cases b : z=1
  · subst z; exact uno 1
  have e : z%4=1 := by unfold T at q; split at q <;> omega
  exact bajar (doble (by omega) e) (uno _)

theorem cuatro {z : Nat} (p : T (T (T (T z)))%9=2) :
    Desde z (T (T (T (T z)))) ∨ ∃ r, z=16*r+11 ∧ T (T (T (T z)))=27*r+20 := by
  by_cases h : z%2=0
  · exact Or.inl (bajar (Or.inl ⟨h,by unfold T; rw [if_pos h]⟩) (tres p))
  by_cases b : z=1
  · subst z; exact Or.inl (base 1)
  by_cases e : z%4=1
  · exact Or.inl (bajar (doble (by omega) e) (dos p))
  have q := par p
  have m : T (T z)=9*(z/4+1)-1 := by unfold T; split <;> split <;> omega
  by_cases v : z%16=11
  · exact Or.inr ⟨z/16,by omega,by rw [m]; unfold T; split <;> split <;> omega⟩
  have u : z%16=3 := by omega
  have d : Baja z (z/2) := by
    refine Or.inr (Or.inr (Or.inr ⟨by omega,by omega,rfl,3^2*(z/4+1),
      ⟨2,z/4+1,by omega,by omega,rfl⟩,by omega⟩))
  have f : T (T (T (T z)))=T (T (T (z/2))) := by
    rw [m]
    unfold T; repeat' first | omega | split
  exact Or.inl (bajar d (by rw [f]; exact tres (by rw [← f]; exact p)))

theorem borde {k H a i : Nat} (n : ¬Apoyada k H a) (w : Puerto k (iterar i a)) :
    H+4≤i ∧ (i=H+4 → ∃ r, iterar H a=16*r+11 ∧ iterar i a=27*r+20) := by
  have p : iterar i a%9=2 := by unfold Puerto at w; omega
  obtain ⟨l,h,e⟩ := equivale.mp w
  have f (j : Nat) (u : j≤H) (q : Desde (iterar j a) (iterar i a)) : False :=
    n ⟨l,_,h,e,_,⟨j,u,q⟩,0,Nat.zero_le _,base _⟩
  have b : H<i := Nat.lt_of_not_ge (fun v => f i v (base _))
  have r := f H (Nat.le_refl _)
  have d : H+4≤i := by
    apply Nat.le_of_not_lt
    intro g
    rcases (show i=H+1 ∨ i=H+2 ∨ i=H+3 by omega) with t|t|t <;>
      rw [t,sumar] at r p
    · exact r (uno _)
    · exact r (dos p)
    exact r (tres p)
  refine ⟨d,fun t => ?_⟩
  rw [t,sumar] at r p ⊢
  exact (cuatro p).resolve_left r

#print axioms par
#print axioms tres
#print axioms cuatro
#print axioms borde
end CuatroEnlace
