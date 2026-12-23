import CodexBCincoPuertas

/- Codex B · La regla de 28 bits tiene una casilla ternaria
   completa a la derecha. Los índices de cada pareja se normalizan
   antes de tomar las filas, sin desplazar el origen. -/
namespace CodexBNudoCorto
open Salidas Reinicios CodexBArranque CodexBCincoPuertas CodexBUltimoBrazo
open CodexBNudoDeV (En dentro origen inyectiva)
open CodexBAjusteEnlace CodexBResiduoTrazo
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s t f x y z q a b : ℕ}

def h (r : ℕ) := peso 16 r+7

def Por (r s q x y : ℕ) :=
  En r x ∧ En s y ∧ (∃ j, iterar 16 x=q+4096*j) ∧ iterar 28 x=V y

def Nudo (r s x y : ℕ) := Por r s (puerta s) x y

theorem ajusta (c : a<27*3^b) (d : V s<27*2^16) (l : a%27=V s%27) :
    ∃ u<2^16, ∃ v<3^b, ∀ n, a+27*3^b*(u+2^16*n)=V (P s (v+3^b*n)) := by
  obtain ⟨u,g,v,k,f⟩ := rectangulo (Nat.Coprime.pow b 16 (by decide : Nat.Coprime 3 2))
    (by positivity) (by positivity) (a:=a/27) (b:=V s/27) (by omega) (by omega)
  have e : a+27*3^b*u=V s+27*2^16*v := by
    rw [mul_assoc,mul_assoc]
    omega
  refine ⟨u,g,v,k,fun n=>?_⟩
  rw [mul_add,←add_assoc,e,P,V,V]
  ring

theorem sale_por (p : Padre r) (g : Padre s) (z : validaPuerta q (V s%27)) :
    Enlace r s 28 (h r) (Por r s q) := by
  have i : iterar 16 r<3^(2+peso 16 r) := by
    rw [add_comm,pow_add]
    exact tamano (b:=3^2) (CodexBTachaPadres.padres.2 r p).2
  obtain ⟨k,b,j,l,f⟩ := rectangulo (Nat.Coprime.pow (2+peso 16 r) 12
    (by decide : Nat.Coprime 3 2)) (by positivity) (by positivity) i z.1
  have m : iterar 12 q<6561 := by
    have e := tamano (J:=12) (b:=1) (r:=q) (by have := z.1;omega)
    rwa [z.2.1,mul_one] at e
  have d : V s<27*2^16 := by have := (CodexBTachaPadres.padres.2 s g).2;rw [V];omega
  have e : 6561*3^(2+peso 16 r)=27*3^h r := by
    rw [h,pow_add,pow_add];ring
  obtain ⟨u,hu,v,hv,eq⟩ := ajusta (b:=h r) (a:=iterar 12 q+6561*j)
    (by rw [←e];omega) d (by have := z.2.2.2.1;omega)
  refine ⟨k+4096*u,by omega,v,hv,fun n=>⟨dentro p _,dentro g _,?_⟩⟩
  let w := u+2^16*n
  have tr (t : ℕ) : iterar 16 (P r t)=iterar 16 r+3^(2+peso 16 r)*t :=
    (avanza r 16 2 t).1
  have a : iterar 16 (P r (k+4096*u+2^28*n))=q+4096*(j+3^(2+peso 16 r)*w) := by
    rw [tr,show k+4096*u+2^28*n=k+4096*w by dsimp only [w];ring,mul_add,←add_assoc,f]
    ring
  refine ⟨⟨_,a⟩,?_⟩
  rw [show 28=16+12 by decide,sumar,a,(levanta z _).1,mul_add,←add_assoc,←mul_assoc,e]
  exact eq _

theorem sale (p : Padre r) (g : Padre s) : Enlace r s 28 (h r) (Nudo r s) :=
  sale_por p g (cinco g)

theorem adelante (m : Nudo r s x y) (n : Nudo t f x z) : s=f ∧ y=z := by
  have e := m.2.2.2.symm.trans n.2.2.2
  have d : y=z := by rw [V,V] at e;omega
  exact ⟨by rw [←m.2.1.2,←n.2.1.2,d],d⟩

theorem atras (m : Nudo r s x z) (n : Nudo t f y z) : r=t ∧ x=y := by
  have c : s=f := m.2.1.2.symm.trans n.2.1.2
  subst f
  obtain ⟨i,e⟩ := m.2.2.1
  obtain ⟨j,d⟩ := n.2.2.1
  have a := m.2.2.2.trans n.2.2.2.symm
  rw [show 28=16+12 by decide,sumar,sumar,e,d,(levanta (cinco m.2.1.1) _).1,
    (levanta (cinco m.2.1.1) _).1] at a
  have l : x=y := inyectiva m.1 n.1 (by omega)
  exact ⟨by rw [←m.1.2,←n.1.2,l],l⟩

end CodexBNudoCorto
#print axioms CodexBNudoCorto.sale_por
#print axioms CodexBNudoCorto.sale
#print axioms CodexBNudoCorto.adelante
#print axioms CodexBNudoCorto.atras
