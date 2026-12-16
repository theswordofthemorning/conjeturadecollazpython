/- El mismo criterio de tres sitios en cualquier corte.
   Avanzar el reloj del origen conserva el certificado. -/
import DosDestinos
namespace TresSitios
open Salidas Conservacion QuinceMenos DosDestinos

def Menor (n y : Nat) := ∃ m j, 0<m ∧ m<n ∧ iterar j m=y
def Abre (n y : Nat) := Menor n y ∨
  (y%3≠0 ∧ Menor n (y/3) ∧ Menor n (3*y+y%3))

theorem lleva {n y : Nat} (a : Menor n y) (i : Nat) : Menor n (iterar i y) := by
  obtain ⟨m,j,p,l,rfl⟩ := a
  exact ⟨m,j+i,p,l,sumar j i m⟩

theorem terna {n x y z : Nat} (h : Certifica x y z) (l : Menor n x) (r : Menor n z) :
    Abre n y := by
  rcases h with (a|a)|a|a
  · exact Or.inl (a.symm ▸ l)
  · exact Or.inl (a.symm ▸ r)
  · unfold Uno at a
    exact Or.inr ⟨by omega,by rwa [show y/3=x by omega],by rwa [show 3*y+y%3=z by omega]⟩
  · unfold Dos at a
    exact Or.inr ⟨by omega,by rwa [show y/3=x by omega],by rwa [show 3*y+y%3=z by omega]⟩

theorem lados {y : Nat} (e : y%3≠0) : Certifica (y/3) y (3*y+y%3) := by
  rcases (show y%3=1 ∨ y%3=2 by omega) with t|t
  · exact Or.inr (Or.inl (by unfold Uno; omega))
  · exact Or.inr (Or.inr (by unfold Dos; omega))

theorem mantiene {n y : Nat} (a : Abre n y) (i : Nat) : Abre n (iterar i y) := by
  rcases a with b|⟨e,l,r⟩
  · exact Or.inl (lleva b i)
  · exact terna (conserva (lados e) i) (lleva l i) (lleva r i)

theorem reduce {n h : Nat} (a : Abre n (iterar h n)) : Reduce n := by
  have basta (i : Nat) (b : Menor n (iterar i n)) : Reduce n := by
    obtain ⟨m,j,p,l,e⟩ := b
    exact ⟨m,p,l,encuentro (i:=i) (j:=j) e.symm⟩
  rcases a with b|⟨e,l,r⟩
  · exact basta h b
  obtain ⟨i,d⟩ := visita (lados e)
  apply basta (h+i)
  rw [sumar]
  rcases d with s|s
  · rw [s]; exact lleva l i
  · rw [s]; exact lleva r i

theorem incluye {n : Nat} (p : 1<n) (b : Menor n n ∨ Menor n (3*n+2)) (k : Nat) :
    Abre n (iterar (k+1) n) := by
  rcases b with h|h
  · exact Or.inl (lleva h _)
  rw [abrir]
  apply mantiene
  rcases Nat.mod_two_eq_zero_or_one n with u|u
  · exact Or.inl ⟨n/2,0,by omega,by omega, (paso (n/2) (by omega)).symm⟩
  have a : Dos (n/2) (T n) (T (3*n+2)) := by
    unfold Dos T
    split <;> split <;> omega
  exact terna (Or.inr (Or.inr a)) ⟨n/2,0,by omega,by omega,rfl⟩ (lleva h 1)

theorem eleva {r M b B u U j : Nat} (p : 0<b) (l : b<r) (d : B≤M)
    (e : ∀ t, iterar j (b+B*t)=u+U*t) (t : Nat) : Menor (r+M*t) (u+U*t) :=
  ⟨b+B*t,j,by omega,Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right _ d),e t⟩

#print axioms mantiene
#print axioms reduce
#print axioms incluye
#print axioms eleva
end TresSitios
