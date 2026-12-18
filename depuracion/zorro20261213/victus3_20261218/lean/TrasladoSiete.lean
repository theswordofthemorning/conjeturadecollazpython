import Siete

namespace TrasladoSiete
open Salidas Reinicios Siete
set_option maxHeartbeats 3000000

abbrev Ficha := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
abbrev Patron := Nat × Nat × Nat × Nat × Nat

def certificar (f : Ficha) : Bool :=
  let (a,w,y,g,s,r,b,m) := f
  decide (a<589824 ∧ 0<a ∧ b<2187 ∧ 0<m ∧ m<a+589824*b ∧
    iterar 16 a=y ∧ peso 16 a=w ∧ peso 30 m=w+9+g ∧
    iterar 30 m+r=3^g*(y+3^(w+2)*b)+s)

def verificar (p : Patron) : Bool :=
  let (g,s,r,h,x) := p
  let z := sitio g s r x
  decide (0<x ∧ x≤2^h ∧ r≤3^g*x+s ∧
    iterar h x=iterar h z ∧ peso h x=peso h z+g)

theorem dos_progresiones {a w y g s r b m : Nat}
    (p : certificar (a,w,y,g,s,r,b,m)=true) (u : Nat) :
    let t := b+2187*u
    let n := a+589824*t
    let v := m+1073741824*u
    let z := y+3^(w+2)*t
    0<v ∧ v<n ∧ iterar 16 n=z ∧ iterar 30 v=sitio g s r z := by
  unfold certificar at p
  dsimp only at p ⊢
  obtain ⟨_,_,_,hm,hlt,hy,hw,hv,he⟩ := of_decide_eq_true p
  refine ⟨by omega,by omega,?_,?_⟩
  · have h₀ := alzar 16 a (9*(b+2187*u))
    rw [show a+589824*(b+2187*u)=a+2^16*(9*(b+2187*u)) by omega,
        h₀.1,hw,hy,Nat.pow_add,Nat.mul_assoc]
  · have hu : 3^(w+9+g)*u=3^g*(3^(w+2)*(2187*u)) := by
      rw [Nat.add_comm (w+9),Nat.pow_add,Nat.mul_assoc]
      rw [show w+9=w+2+7 by omega,Nat.pow_add (n:=7) (m:=w+2),Nat.mul_assoc]
    have hu' : 3^g*(y+3^(w+2)*(b+2187*u)) =
        3^g*(y+3^(w+2)*b)+3^(w+9+g)*u := by
      rw [hu,Nat.mul_add (3^(w+2)),←Nat.add_assoc,Nat.mul_add (3^g)]
    unfold sitio
    rw [show m+1073741824*u=m+2^30*u by omega,(alzar 30 m u).1,hv,hu']
    omega

theorem por_prefijo {g s r h x : Nat} (p : verificar (g,s,r,h,x)=true) (v : Nat) :
    iterar h (x+2^h*v) = iterar h (sitio g s r (x+2^h*v)) := by
  unfold verificar at p
  dsimp only at p
  obtain ⟨_,_,hb,hi,hw⟩ := of_decide_eq_true p
  have e : sitio g s r (x+2^h*v) = sitio g s r x + 2^h*(3^g*v) := by
    unfold sitio
    rw [Nat.mul_add,Nat.mul_left_comm (3^g) (2^h)]
    omega
  rw [e,(alzar _ _ _).1,(alzar _ _ _).1,hi,hw,Nat.pow_add,Nat.mul_assoc]

theorem socio {a w y g s r b m h x : Nat}
    (p : certificar (a,w,y,g,s,r,b,m)=true) (f : verificar (g,s,r,h,x)=true)
    (u v : Nat) (e : y+3^(w+2)*(b+2187*u)=x+2^h*v) :
    let n := a+589824*(b+2187*u)
    let z := m+1073741824*u
    0<z ∧ z<n ∧ iterar (16+h) n = iterar (30+h) z := by
  obtain ⟨h₁,h₂,hn,hz⟩ := dos_progresiones p u
  refine ⟨h₁,h₂,?_⟩
  rw [sumar,hn,sumar 30,hz,e]
  exact por_prefijo f v

#print axioms dos_progresiones
#print axioms por_prefijo
#print axioms socio
end TrasladoSiete
