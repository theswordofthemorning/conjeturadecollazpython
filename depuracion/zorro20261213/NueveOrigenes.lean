/- Orígenes por T antes de reservar un sufijo. El nuevo prefijo puede
   visitar un valor inferior al punto de empalme m. -/
import TamanoRetorno
namespace NueveOrigenes
open Salidas TamanoRetorno

theorem ocho (n : Nat) {m : Nat} (h : m%9=8) :
    ∃ b j, b%9=2 ∧ j≤4+n ∧ iterar j b=m ∧
      (3*b+4≤8*m ∨ 3^n*(b+16)≤16*2^n*(m+1)) := by
  induction n generalizing m with
  | zero => exact ⟨2^4*m,4,by omega,by omega,pares m 4,Or.inr (by omega)⟩
  | succ n ih =>
    let a := (2*m-1)/3
    have e : 3*a+1=2*m := by unfold a; omega
    have f : T a=m := paso m (Or.inr ⟨by omega,e⟩)
    have subir : ∀ b j, iterar j b=a → iterar (j+1) b=m := by
      intro b j r
      rw [sumar,r]
      exact f
    rcases (show a%9=2 ∨ a%9=5 ∨ a%9=8 by omega) with p|p|p
    · exact ⟨a,1,p,by omega,f,Or.inl (by omega)⟩
    · exact ⟨2^2*a,3,by omega,by omega,subir _ 2 (pares a 2),Or.inl (by omega)⟩
    obtain ⟨b,j,q,t,u,v⟩ := ih p
    refine ⟨b,j+1,q,by omega,subir _ _ u,?_⟩
    rcases v with v|v
    · exact Or.inl (by omega)
    right
    have l := Nat.mul_le_mul_left (16*2^n) (by omega : 3*(a+1)≤2*(m+1))
    rw [Nat.mul_left_comm _ 3,Nat.mul_left_comm _ 2] at l
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc 3,Nat.mul_left_comm 16,Nat.mul_assoc 2]
    omega

theorem cuatro (n : Nat) {m : Nat} (h : m%9=4) :
    ∃ b j, b%9=2 ∧ j≤5+n ∧ iterar j b=m ∧
      (3*b+4≤16*m ∨ 3^n*(b+16)≤16*2^n*(2*m+1)) := by
  obtain ⟨b,j,q,t,u,v⟩ := ocho n (m:=2*m) (by omega)
  exact ⟨b,j+1,q,by omega,by rw [sumar,u]; exact pares m 1,by omega⟩

theorem estable {m : Nat} (h : m%9=4 ∨ m%9=8) :
    ∃ b j, b%9=2 ∧ iterar j b=m ∧
      ((m%9=4 ∧ j≤10 ∧ 3*b+4≤16*m) ∨ (m%9=8 ∧ j≤9 ∧ 3*b+4≤8*m)) := by
  rcases h with h|h
  · obtain ⟨b,j,q,t,u,v⟩ := cuatro 5 h
    exact ⟨b,j,q,u,Or.inl ⟨h,t,by omega⟩⟩
  obtain ⟨b,j,q,t,u,v⟩ := ocho 5 h
  exact ⟨b,j,q,u,Or.inr ⟨h,t,by omega⟩⟩

theorem pasos (n : Nat) {m : Nat} (h : m%3≠0) :
    ∃ b j, b%9=2 ∧ j≤5+n ∧ iterar j b=m ∧ (b≤8*m ∨ 3^n*b≤32*2^n*m) := by
  rcases (show m%9=1 ∨ m%9=2 ∨ m%9=4 ∨ m%9=5 ∨ m%9=7 ∨ m%9=8 by omega) with c|c|c|c|c|c
  · exact ⟨2^1*m,1,by omega,by omega,pares m 1,Or.inl (by omega)⟩
  · exact ⟨m,0,c,by omega,rfl,Or.inl (by omega)⟩
  · obtain ⟨b,j,q,t,u,v⟩ := ocho n (m:=2*m) (by omega)
    refine ⟨b,j+1,q,by omega,by rw [sumar,u]; exact pares m 1,?_⟩
    rcases v with v|v
    · exact Or.inl (by omega)
    right
    rw [Nat.mul_add (3^n),Nat.mul_add (16*2^n),← Nat.mul_assoc (16*2^n),
      Nat.mul_right_comm 16,show 16*2=32 by decide,Nat.mul_one,Nat.mul_comm _ 16] at v
    have z := Nat.pow_le_pow_left (by decide : 2≤3) n
    omega
  · exact ⟨2^2*m,2,by omega,by omega,pares m 2,Or.inl (by omega)⟩
  · exact ⟨2^3*m,3,by omega,by omega,pares m 3,Or.inl (by omega)⟩
  obtain ⟨b,j,q,t,u,v⟩ := ocho n c
  refine ⟨b,j,q,by omega,u,?_⟩
  rcases v with v|v
  · exact Or.inl (by omega)
  right
  have d := Nat.mul_le_mul_left (3^n) (by omega : b≤b+16)
  have l := Nat.mul_le_mul_left (16*2^n) (by omega : m+1≤2*m)
  rw [← Nat.mul_assoc (16*2^n), Nat.mul_right_comm 16 (2^n) 2,show 16*2=32 by decide] at l
  omega

theorem nueve {m : Nat} (h : m%3≠0) : ∃ b j, b%9=2 ∧ j≤9 ∧ iterar j b=m ∧ b≤8*m := by
  obtain ⟨b,j,q,t,u,v⟩ := pasos 4 h
  exact ⟨b,j,q,t,u,by omega⟩

theorem reservas {k H J L x m i : Nat} (v : Local H J L x m i)
    (c : m%3≠0) (g :
        (i+5≤J ∧ 32*m<9*k+2) ∨ (i+6≤J ∧ 64*m<3*(9*k+2)) ∨
        (i+7≤J ∧ 128*m<9*(9*k+2)) ∨ (i+8≤J ∧ 256*m<27*(9*k+2)) ∨
        (i+9≤J ∧ 8*m<9*k+2)) : Contacto k H J x := by
  have unir : ∀ b j, b%9=2 → j+i≤J → iterar j b=m → b<9*k+2 → Contacto k H J x := by
    intro b j p t u l
    exact cerrar v (l:=b/9) (by omega) (Or.inl (by omega)) t u
  rcases g with g|g|g|g|g
  · exact cinco v c g.2 g.1
  · obtain ⟨b,j,p,t,u,r⟩ := pasos 1 c
    exact unir b j p (by omega) u (by omega)
  · obtain ⟨b,j,p,t,u,r⟩ := pasos 2 c
    exact unir b j p (by omega) u (by omega)
  · obtain ⟨b,j,p,t,u,r⟩ := pasos 3 c
    exact unir b j p (by omega) u (by omega)
  obtain ⟨b,j,p,t,u,r⟩ := nueve c
  exact unir b j p (by omega) u (by omega)

#print axioms ocho
#print axioms cuatro
#print axioms estable
#print axioms pasos
#print axioms nueve
#print axioms reservas
end NueveOrigenes
