/- Primera igualdad de dos prefijos para un desfase d fijo. -/
import LlegadasDesvio
namespace EntradaRacha
open Salidas RachaDerecha DesvioDerecha FamiliasDesvio LlegadasDesvio

def Nueva (k A i d : Nat) := 0<k ∧ Sitio k A ∧ (∃ v, 81*k+21=2^i*v) ∧
  iterar (d+i) A=iterar i (81*k+20) ∧
  ∀ p, p<i → iterar (d+p) A≠iterar p (81*k+20)

theorem desfasarUno {A d y : Nat} (h : y%2=1) (e : iterar d A=3*y+1) :
    iterar (d+1) A=iterar 1 y := by
  rw [sumar,e]
  change T (3*y+1)=T y
  unfold T; split <;> split <;> omega

theorem desfasarDos {A d y : Nat} (h : y%4=3) (e : iterar d A=9*y+5) :
    iterar (d+2) A=iterar 2 y ∧ iterar (d+1) A≠iterar 1 y := by
  have f : iterar (d+1) A=3*T y+1 := by
    rw [sumar,e]
    change T (9*y+5)=3*T y+1
    unfold T; split <;> split <;> omega
  have y1 : T y%2=1 := by unfold T; split <;> omega
  refine ⟨desfasarUno y1 f,?_⟩
  change iterar (d+1) A≠T y
  omega

theorem orden {k A i d : Nat} (p : 0<i) (h : d≤28) (a : Nueva k A i d) :
    (i=1 ∧ Uno k A d) ∨ (i=2 ∧ Dos k A d) := by
  obtain ⟨g,s,⟨v,z⟩,e,f⟩ := a
  have v1 := Nat.pow_dvd_pow 2 p
  have t : 2^1 ∣ 81*k+21 := z ▸ Nat.dvd_trans v1 (Nat.dvd_mul_right _ v)
  rcases clasificacion g s h z e with u|u|u
  · exact False.elim (f 0 p u)
  · have m := desfasarUno (by omega : (81*k+20)%2=1) u.2.1
    have : ¬1<i := fun r => f _ r m
    exact Or.inl ⟨by omega,u⟩
  have m : 2≤i := by
    by_cases l : i=1
    · subst i
      rw [sumar,u.2.1] at e
      change T (9*(81*k+20)+5)=T (81*k+20) at e
      unfold T at e; split at e <;> split at e <;> omega
    omega
  have l : 2^2 ∣ 81*k+21 := z ▸ Nat.dvd_trans (Nat.pow_dvd_pow 2 m) (Nat.dvd_mul_right _ v)
  have q := (desfasarDos (by omega : (81*k+20)%4=3) u.2.1).1
  have : ¬2<i := fun r => f _ r q
  exact Or.inr ⟨by omega,u⟩

theorem uno {k A d : Nat} (h : 0<k) (t : k%2=1) (s : Sitio k A)
    (e : iterar d A=3*(81*k+20)+1) : Nueva k A 1 d := by
  refine ⟨h,s,⟨(81*k+21)/2,by omega⟩,desfasarUno (by omega) e,?_⟩
  intro p l
  rw [show p=0 by omega]
  change iterar d A≠81*k+20
  omega

theorem dos {k A d : Nat} (h : 0<k) (t : k%4=3) (s : Sitio k A)
    (e : iterar d A=9*(81*k+20)+5) : Nueva k A 2 d := by
  have q := desfasarDos (by omega : (81*k+20)%4=3) e
  refine ⟨h,s,⟨(81*k+21)/4,by omega⟩,q.1,?_⟩
  intro p l
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
  · change iterar d A≠81*k+20
    omega
  exact q.2

#print axioms desfasarUno
#print axioms desfasarDos
#print axioms orden
#print axioms uno
#print axioms dos
end EntradaRacha
