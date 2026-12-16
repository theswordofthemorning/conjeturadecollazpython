/- Tras una cadena decreciente se admite una sola salida final.
   La igualdad de dos valores obtenidos implica reunión eventual. -/
import VecinasPrefijo
namespace HuellaPrefijo
open Salidas Copa TresUnos RaicesGrafo RachaDerecha VecinasPrefijo

def Ultima (a b : Nat) :=
    b=a ∨ (a%2=1 ∧ b=T a) ∨ (b=2*a+1 ∧ ∃ F, FinImpar a F ∧ F%4=3)
def Desde (z b : Nat) := ∃ n a, Camino z n a ∧ Ultima a b
def Huella (H x b : Nat) := ∃ i, i≤H ∧ Desde (iterar i x) b
def Cruce (H x y : Nat) := ∃ b, Huella H x b ∧ Huella H y b
def Apoyada (k H x : Nat) := ∃ l a, l<k ∧ Lado l a ∧ Cruce H x a

theorem recorrer {z b n : Nat} (p : Camino z n b) : Junta z b := by
  induction p with
  | fin => exact ⟨0,0,rfl⟩
  | paso h _ ih => exact trans (junta h) ih

theorem misma {x H b : Nat} (p : Huella H x b) : Junta x b := by
  obtain ⟨i,_,n,a,t,h⟩ := p
  apply trans (Triangulo.camino i rfl)
  apply trans (recorrer t)
  rcases h with rfl|⟨_,rfl⟩|⟨rfl,F,v,r⟩
  · exact ⟨0,0,rfl⟩
  · exact ⟨1,0,rfl⟩
  exact superior v r

theorem encuentro {x y H : Nat} (p : Cruce H x y) : Junta x y := by
  obtain ⟨b,a,c⟩ := p
  obtain ⟨i,j,h⟩ := misma c
  exact TresUnos.trans (misma a) ⟨j,i,h.symm⟩

theorem base (z : Nat) : Desde z z := ⟨0,z,.fin _,Or.inl rfl⟩

theorem bajar {a b c : Nat} (h : Baja a b) (p : Desde b c) : Desde a c := by
  obtain ⟨n,t,l,u⟩ := p
  exact ⟨n+1,t,.paso h l,u⟩

theorem anterior {z : Nat} (r : z%3≠0) :
    ∃ b, Desde z b ∧ b%9=2 ∧ b≤2*z+1 := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    have g : 0<z := by omega
    by_cases h : z%2=0
    · obtain ⟨b,p,u,v⟩ := ih (z/2) (by omega) (by omega)
      exact ⟨b,bajar (Or.inl ⟨h,rfl⟩) p,u,by omega⟩
    by_cases w : z%3=1
    · exact ⟨T z,⟨0,z,.fin _,Or.inr (Or.inl ⟨by omega,rfl⟩)⟩,
        by unfold T; split <;> omega,by unfold T; split <;> omega⟩
    rcases (show z%9=2 ∨ z%9=5 ∨ z%9=8 by omega) with t|t|t
    · exact ⟨z,base _,t,by omega⟩
    · obtain ⟨F,p,q⟩ := existe z
      by_cases u : F%4=3
      · exact ⟨2*z+1,⟨0,z,.fin _,Or.inr (Or.inr ⟨rfl,F,p,u⟩)⟩,by omega,by omega⟩
      have l : Baja z (z/2) := Or.inr (Or.inr (Or.inr ⟨by omega,by omega,rfl,F,p,by omega⟩))
      exact ⟨z/2,bajar l (base _),by omega,by omega⟩
    let a := (2*z-1)/3
    have e : 3*a+1=2*z := by unfold a; omega
    obtain ⟨b,p,u,v⟩ := ih a (by omega) (by omega)
    exact ⟨b,bajar (Or.inr (Or.inr (Or.inl ⟨by omega,e⟩))) p,u,by omega⟩

theorem corte {k i H z : Nat} (p : Lado k z) (l : i≤H)
    (t : 2*(iterar i z+1)≤9*k+2) : Apoyada k H z := by
  have w : Sitio (k+1) z := by
    rcases p with p|p
    · exact Or.inl ⟨k,by omega,p⟩
    exact Or.inr ⟨k,by omega,p⟩
  obtain ⟨b,h,u,v⟩ := anterior (PredecesorSalida.distinto w i)
  exact ⟨b/9,b,by omega,Or.inl (by omega),b,⟨i,l,h⟩,0,Nat.zero_le _,base _⟩

theorem directos {x y H : Nat} (p : ∃ i j, i≤H ∧ j≤H ∧ iterar i x=iterar j y) :
    Cruce H x y := by
  obtain ⟨i,j,l,u,v⟩ := p
  exact ⟨_,⟨i,l,base _⟩,j,u,by rw [← v]; exact base _⟩

theorem incluye {k H z : Nat} (a : Lado k z) (p : InduccionAisladas.Apoyo k H z) :
    Apoyada k H z := by
  rcases p with ⟨l,b,i,j,g,h,t,u,v⟩|⟨i,t,_,u⟩
  · exact ⟨l,b,g,h,directos ⟨i,j,t,u,v⟩⟩
  exact corte a t (by omega)

#print axioms encuentro
#print axioms anterior
#print axioms corte
#print axioms incluye
end HuellaPrefijo
