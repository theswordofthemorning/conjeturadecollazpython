/- Primeras coincidencias dos pasos después de la racha inicial. -/
import FechasDerecha
namespace DosTrasRacha
open Salidas RachaDerecha FechasDerecha

def Rama (k s F : Nat) := ∃ v, 81*k+21=2^s*v ∧ v%2=1 ∧ F=3^s*v
def Otro (k A s j : Nat) := Sitio k A ∧
    iterar j A=iterar (s+2) (81*k+20) ∧
    (0<j → iterar (j-1) A≠iterar (s+1) (81*k+20))

theorem final {k s F : Nat} (e : Rama k s F) :
    iterar s (81*k+20)+1=F ∧ 2*iterar (s+1) (81*k+20)+1=F ∧
    F%2=1 ∧ F%3=0 := by
  obtain ⟨v,h,o,rfl⟩ := e
  have l := Triangulo.racha s (81*k+20) v h
  have t : 3^s*v%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod,o]
    simp
  refine ⟨l,?_,t,?_⟩
  · rw [sumar]
    change 2*T (iterar s (81*k+20))+1=_
    unfold T; split <;> omega
  cases s with
  | zero => simp only [Nat.pow_zero,Nat.one_mul] at h ⊢; omega
  | succ s => rw [Nat.pow_succ',Nat.mul_assoc]; omega

theorem umbral {k s F : Nat} (e : Rama k s F) :
    (F%4=1 ∧ 4*iterar (s+2) (81*k+20)+1=F) ∨
    (F%4=3 ∧ 4*iterar (s+2) (81*k+20)+1=3*F) := by
  obtain ⟨_,r,t,_⟩ := final e
  rw [show s+2=s+1+1 by omega,sumar (s+1) 1]
  change (_ ∧ 4*T (iterar (s+1) (81*k+20))+1=F) ∨
    (_ ∧ 4*T (iterar (s+1) (81*k+20))+1=3*F)
  unfold T; split <;> omega

theorem directo {k s F A : Nat} (g : 0<k) (e : Rama k s F) (p : Otro k A s 0) :
    s=3 ∧ F%4=1 ∧ k%32=19 ∧ A=81*(27*(k/32)+16)+20 := by
  obtain ⟨a,y,_⟩ := p
  change A=iterar (s+2) (81*k+20) at y
  have t := umbral e
  rw [← y] at t
  clear y
  obtain ⟨v,h,_,rfl⟩ := e
  have mn := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2≤3) s)
  have l : A<81*k+20 := by rcases a with ⟨l,b,c⟩|⟨l,b,c⟩ <;> omega
  obtain ⟨b,u,q⟩ : ∃ b, b<k ∧ A=81*b+20 := by
    rcases a with ⟨b,u,q⟩|r
    · omega
    exact r
  rcases t with ⟨f,t⟩|⟨f,t⟩
  case inr =>
    cases s with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at h t; omega
    | succ s =>
      have y := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2≤3) s)
      rw [Nat.pow_succ',Nat.mul_assoc] at h
      rw [Nat.pow_succ',Nat.mul_assoc] at t
      omega
  clear a u mn
  have sm : s<4 := by
    apply Nat.lt_of_not_ge
    intro u
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le u
    have f := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2≤3) d)
    rw [Nat.pow_add, Nat.mul_assoc] at h
    rw [Nat.pow_add, Nat.mul_assoc] at t
    omega
  have eq : s=3 := by
    rcases (show s=0 ∨ s=1 ∨ s=2 ∨ s=3 by omega) with rfl|rfl|rfl|rfl <;> omega
  subst s
  have lin : 32*b+1=27*k := by omega
  have r : k%32=19 := by omega
  exact ⟨rfl,f,r,by omega⟩

#print axioms final
#print axioms umbral
#print axioms directo
end DosTrasRacha
