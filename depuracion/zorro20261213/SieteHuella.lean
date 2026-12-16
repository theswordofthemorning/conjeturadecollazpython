/- El visitante puede anteponer bajadas si sólo queda una ruta Desde m.
   En la clase 4 módulo 9 una D ahorra dos pasos ordinarios. -/
import NueveOrigenes
namespace SieteHuella
open HuellaPrefijo Salidas VecinasPrefijo

def Acceso (J b m : Nat) := ∀ y, Desde m y → Huella J b y

theorem directo {m j J b : Nat} (t : j≤J) (u : iterar j b=m) : Acceso J b m :=
  fun _ p => ⟨j,t,by rwa [u]⟩

theorem gratis (m n J : Nat) : Acceso J (2^n*m) m := by
  intro y p
  refine ⟨0,Nat.zero_le J,?_⟩
  change Desde (2^n*m) y
  induction n with
  | zero => simpa using p
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact bajar (b:=2^n*m) (Or.inl ⟨by omega,by omega⟩) ih

theorem cuatro {m : Nat} (h : m%9=4) :
    ∃ a, 3*a+1=4*m ∧ (a%9=2 ∨ a%9=5 ∨ a%9=8) ∧ Baja a m := by
  refine ⟨(4*m-1)/3,by omega,by omega,Or.inr (Or.inl ?_)⟩
  omega

theorem cero {m : Nat} (h : m%3≠0) :
    ∃ b, b%9=2 ∧ Acceso 0 b m ∧ 3*b≤64*m := by
  rcases (show m%9=1 ∨ m%9=2 ∨ m%9=4 ∨ m%9=5 ∨ m%9=7 ∨ m%9=8 by omega) with c|c|c|c|c|c
  · exact ⟨_,by omega,gratis m 1 0,by omega⟩
  · exact ⟨_,by omega,gratis m 0 0,by omega⟩
  · obtain ⟨a,e,r,d⟩ := cuatro c
    have v : ∃ j, j≤4 ∧ (2^j*a)%9=2 ∧ 2^j*a≤16*a := by
      rcases r with r|r|r
      · exact ⟨0,by omega,by omega,by omega⟩
      · exact ⟨2,by omega,by omega,by omega⟩
      exact ⟨4,by omega,by omega,by omega⟩
    obtain ⟨j,_,q,l⟩ := v
    exact ⟨_,q,fun y p => gratis a j 0 y (bajar d p),by omega⟩
  · exact ⟨_,by omega,gratis m 2 0,by omega⟩
  · exact ⟨_,by omega,gratis m 3 0,by omega⟩
  exact ⟨_,by omega,gratis m 4 0,by omega⟩

theorem pasos (n : Nat) {m : Nat} (h : m%3≠0) :
    ∃ b, b%9=2 ∧ Acceso (4+n) b m ∧ (b≤8*m ∨ 3^n*(3*b)≤64*2^n*m) := by
  have caso : ∀ a, a%9=8 → 3*a≤4*m → ∃ b, b%9=2 ∧ Acceso (4+n) b a ∧
      (b≤8*m ∨ 3^n*(3*b)≤64*2^n*m) := by
    intro a r v
    obtain ⟨b,j,z,t,e,g⟩ := NueveOrigenes.ocho n r
    refine ⟨b,z,directo t e,?_⟩
    rcases g with g|g
    · exact Or.inl (by omega)
    right
    have u := Nat.mul_le_mul_left (16*2^n) (show 3*(a+1)≤4*m+3 by omega)
    rw [Nat.mul_left_comm _ 3,Nat.mul_add _ (4*m), Nat.mul_left_comm (16*2^n) 4,
      ← Nat.mul_assoc 4,← Nat.mul_assoc 4,show 4*16=64 by decide,Nat.mul_comm (16*2^n) 3] at u
    rw [Nat.mul_add (3^n),Nat.mul_comm _ 16] at g
    rw [Nat.mul_left_comm]
    have z' := Nat.pow_le_pow_left (by decide : 2≤3) n
    omega
  rcases (show m%9=1 ∨ m%9=2 ∨ m%9=4 ∨ m%9=5 ∨ m%9=7 ∨ m%9=8 by omega) with c|c|c|c|c|c
  · exact ⟨_,by omega,gratis m 1 _,Or.inl (by omega)⟩
  · exact ⟨_,by omega,gratis m 0 _,Or.inl (by omega)⟩
  · obtain ⟨a,e,r,d⟩ := cuatro c
    rcases r with r|r|r
    · exact ⟨a,r,fun y p => ⟨0,Nat.zero_le _,bajar d p⟩,Or.inl (by omega)⟩
    · exact ⟨2^2*a,by omega,fun y p => gratis a 2 _ y (bajar d p),Or.inl (by omega)⟩
    obtain ⟨b,z,g,u⟩ := caso a r (by omega)
    exact ⟨b,z,fun y p => g y (bajar d p),u⟩
  · exact ⟨_,by omega,gratis m 2 _,Or.inl (by omega)⟩
  · exact ⟨_,by omega,gratis m 3 _,Or.inl (by omega)⟩
  exact caso m c (by omega)

theorem siete {m : Nat} (h : m%3≠0) : ∃ b, b%9=2 ∧ Acceso 7 b m ∧ b≤8*m := by
  obtain ⟨b,g,p,u⟩ := pasos 3 h
  exact ⟨b,g,p,by omega⟩

#print axioms cero
#print axioms pasos
#print axioms siete
end SieteHuella
