/- Familias exactas de primeras entradas a desfase fijo y reducción del
   prefijo impar para el plazo de la franja de altura 20. -/
import EntradaRacha
namespace UmbralesRacha
open Salidas RachaDerecha DesvioDerecha FamiliasDesvio LlegadasDesvio EntradaRacha

theorem plazos {k A i d : Nat} (a : Nueva k A i d) :
    (1≤i → 22≤d) ∧ (2≤i → 28≤d) ∧ (3≤i → 29≤d) := by
  by_cases h : d≤28 ∧ 0<i
  · rcases orden h.2 h.1 a with ⟨p,q⟩|⟨p,q⟩ <;> have := q.1 <;> omega
  omega

theorem bordeUno (k A : Nat) : Nueva k A 1 22 ↔ k%2=1 ∧ Veintidos k A := by
  constructor
  · intro a
    obtain ⟨v,h⟩ := a.2.2.1
    rcases orden (by decide) (by decide) a with ⟨_,q⟩|⟨p,_⟩
    · exact ⟨by omega,borde22 a.2.1 q⟩
    contradiction
  rintro ⟨h,v⟩
  exact uno (by omega) h (veintidos v).1 (veintidos v).2

theorem siguiente (k A : Nat) : Nueva k A 1 23 ↔ k%2=1 ∧ Veintitres k A := by
  constructor
  · intro a
    obtain ⟨v,h⟩ := a.2.2.1
    rcases orden (by decide) (by decide) a with ⟨_,q⟩|⟨p,_⟩
    · exact ⟨by omega,borde23 a.2.1 q⟩
    contradiction
  rintro ⟨h,v⟩
  exact uno (by omega) h (veintitres v).1 (veintitres v).2

theorem bordeDos (k A : Nat) : Nueva k A 2 28 ↔ k%4=3 ∧ Veintiocho k A := by
  constructor
  · intro a
    obtain ⟨v,h⟩ := a.2.2.1
    rcases orden (by decide) (by decide) a with ⟨p,_⟩|⟨_,q⟩
    · contradiction
    exact ⟨by omega,borde28 a.2.1 q⟩
  rintro ⟨h,v⟩
  exact dos (by omega) h (veintiocho v).1 (veintiocho v).2

theorem testigos :
    Nueva 3835215 272418815 1 22 ∧ Nueva 12692565 (81*7420283+20) 1 23 ∧
    Nueva 712891 40009727 2 28 ∧ Nueva 593619467 33315815423 2 28 :=
  ⟨(bordeUno _ _).mpr ⟨by decide,0,rfl,rfl⟩,
   (siguiente _ _).mpr ⟨by decide,0,rfl,rfl⟩,
   (bordeDos _ _).mpr ⟨by decide,Or.inl ⟨0,rfl,rfl⟩⟩,
   (bordeDos _ _).mpr ⟨by decide,Or.inr ⟨1,rfl,rfl⟩⟩⟩

theorem veinticuatro {k A i j v : Nat} (g : 0<k) (s : Sitio k A)
    (h : j≤24) (z : 81*k+21=2^i*v) (e : iterar j A=iterar i (81*k+20)) :
    i<j ∧ (iterar (j-i) A=81*k+20 ∨ (0<i ∧ k%2=1 ∧
      ((j-i=22 ∧ Veintidos k A) ∨ (j-i=23 ∧ Veintitres k A)))) := by
  have l : A<81*k+20 := by rcases s with ⟨l,a,b⟩|⟨l,a,b⟩ <;> omega
  have b := antes (y:=81*k+20) z l e
  refine ⟨b,?_⟩
  by_cases p : i=0
  · subst i; exact Or.inl e
  have m : 2^1 ∣ 81*k+21 := by
    rw [z]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1≤i)) (Nat.dvd_mul_right _ _)
  rcases clasificacion (d:=j-i) g s (by omega) z
      (by rwa [show j-i+i=j by omega]) with r|r|r
  · exact Or.inl r
  · refine Or.inr ⟨by omega,by omega,?_⟩
    have := r.1
    rcases (show j-i=22 ∨ j-i=23 by omega) with q|q
    · exact Or.inl ⟨q,borde22 s (q ▸ r)⟩
    exact Or.inr ⟨q,borde23 s (q ▸ r)⟩
  have := r.1
  omega

theorem franja {k A i j v : Nat} (g : 0<k) (u : k<3835215) (s : Sitio k A)
    (h : j≤24) (z : 81*k+21=2^i*v) (e : iterar j A=iterar i (81*k+20)) :
    i<j ∧ iterar (j-i) A=81*k+20 := by
  obtain ⟨r,b⟩ := veinticuatro g s h z e
  refine ⟨r,b.resolve_right ?_⟩
  rintro ⟨_,_,⟨_,t,q,_⟩|⟨_,t,q,_⟩⟩
  · rw [q] at u; exact Nat.not_lt_of_ge (Nat.le_add_right _ _) u
  rw [q] at u
  exact Nat.not_lt_of_ge (Nat.le_trans (by decide : 3835215≤12692565) (Nat.le_add_right _ _)) u

#print axioms plazos
#print axioms bordeUno
#print axioms siguiente
#print axioms bordeDos
#print axioms testigos
#print axioms veinticuatro
#print axioms franja
end UmbralesRacha
