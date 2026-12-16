/- Dos fechas concretas de la obligación de llegar a un inicio menor. -/
import CuatroEnlace
namespace CincoEnlace
open Salidas VecinasPrefijo HuellaPrefijo RaicesGrafo PuertosHuella CuatroEnlace

def Forma (z b : Nat) :=
    (∃ r, z=32*r+22 ∧ b=27*r+20) ∨
    (∃ r, z=32*r+7 ∧ b=81*r+20) ∨ (∃ r, z=32*r+23 ∧ b=27*r+20)

theorem cinco {z : Nat} (p : T (T (T (T (T z))))%9=2) :
    Desde z (T (T (T (T (T z))))) ∨ Forma z (T (T (T (T (T z))))) := by
  by_cases h : z%2=0
  · rcases cuatro p with v|⟨r,e,w⟩
    · exact Or.inl (bajar (Or.inl ⟨h,by unfold T; rw [if_pos h]⟩) v)
    exact Or.inr (Or.inl ⟨r,by unfold T at e; split at e <;> omega,w⟩)
  by_cases b : z=1
  · subst z; exact Or.inl (uno 1)
  by_cases e : z%4=1
  · exact Or.inl (bajar (doble (by omega) e) (tres p))
  have q := par p
  have m : T (T z)=9*(z/4+1)-1 := by unfold T; split <;> split <;> omega
  rw [m] at q
  have u : z%16=3 ∨ z%32=7 ∨ z%32=23 := by unfold T at q; split at q <;> omega
  rcases u with u|u|u
  · have d : Baja z (z/2) := by
      refine Or.inr (Or.inr (Or.inr ⟨by omega,by omega,rfl,3^2*(z/4+1),
        ⟨2,z/4+1,by omega,by omega,rfl⟩,by omega⟩))
    have f : T (T (T (T z)))=T (T (T (z/2))) := by
      rw [m]
      unfold T; repeat' first | omega | split
    rw [f] at p ⊢
    left
    apply bajar d
    rcases cuatro p with v|⟨r,l,_⟩
    · exact v
    omega
  · exact Or.inr (Or.inr (Or.inl ⟨z/32,by omega,by
      rw [m]; unfold T; repeat' first | omega | split⟩))
  exact Or.inr (Or.inr (Or.inr ⟨z/32,by omega,by
    rw [m]; unfold T; repeat' first | omega | split⟩))

theorem cuarta {k H a : Nat} (n : ¬Apoyada k H a) :
    Puerto k (iterar (H+4) a) ↔ ∃ r, iterar H a=16*r+11 ∧ Puerto k (27*r+20) := by
  constructor
  · intro v
    obtain ⟨r,e,w⟩ := (borde n v).2 rfl
    exact ⟨r,e,by rwa [← w]⟩
  rintro ⟨r,e,w⟩
  rw [sumar,e,show iterar 4 (16*r+11)=27*r+20 by
    change T (T (T (T (16*r+11))))=_
    unfold T; repeat' first | omega | split]
  exact w

theorem quinta {k H a : Nat} (n : ¬Apoyada k H a) :
    Puerto k (iterar (H+5) a) ↔ ∃ b, Forma (iterar H a) b ∧ Puerto k b := by
  constructor
  · intro v
    have p : iterar (H+5) a%9=2 := by unfold Puerto at v; omega
    refine ⟨_,?_,v⟩
    obtain ⟨l,t,u⟩ := equivale.mp v
    rw [sumar] at p u ⊢
    exact (cinco p).resolve_left fun d => n ⟨l,_,t,u,_,⟨H,by omega,d⟩,0,Nat.zero_le _,base _⟩
  rintro ⟨b,u,v⟩
  rw [sumar,show iterar 5 (iterar H a)=b by
    generalize iterar H a = z at u ⊢
    change T (T (T (T (T z))))=b
    rcases u with ⟨r,rfl,rfl⟩|⟨r,rfl,rfl⟩|⟨r,rfl,rfl⟩ <;>
      unfold T <;> repeat' first | omega | split]
  exact v

#print axioms cinco
#print axioms cuarta
#print axioms quinta
end CincoEnlace
