/- Clasificación de las entradas con j−i≤28 en una racha inicial de y. -/
import TablaMolde
import PasoPar
namespace DesvioDerecha
open Salidas TresUnos RachaDerecha EntradaDirecta MoldeFino PesoDesvio

def Uno (k A d : Nat) := 22≤d ∧ iterar d A=3*(81*k+20)+1 ∧
  (d=22 → 2^10*(1026+2^12*k)=3^10*(A+1)) ∧
  (d=23 → 2^11*(1026+2^12*k)=3^11*(A+1))

def Dos (k A d : Nat) := d=28 ∧ iterar d A=9*(81*k+20)+5 ∧
  (2^14*(4154+2^14*k)=3^14*(A+1) ∨ 2^14*(4156+2^14*k)=3^14*(A+1))

theorem salidaUno {k A n D d b : Nat} (g : 0<k) (s : Sitio k A) (p : d=n+D)
    (o : 12≤D) (t : D=12 → b=1025) (u : iterar n A=b+2^D*k)
    (e : iterar d A+2=3^1*(81*k+21)) (l : 10≤peso n A) : Uno k A d := by
  have i := IntervaloVisitantes.limite n A
  refine ⟨by omega,by omega,?_,?_⟩
  · intro d1
    have dn : D=12 := by omega
    have nn : n=10 := by omega
    have e1 := completa (by omega : peso n A=n)
    rw [u,t dn,dn,nn] at e1
    rw [← e1]
    congr 1
    omega
  intro d1
  obtain ⟨dn,nn,w⟩ := PasoPar.once s g (by omega : n+D=23) o (by omega)
  have e1 := completa w
  rw [u,t dn,dn,nn] at e1
  rw [← e1]
  congr 1
  omega

theorem salidaDos {k A n d b : Nat} (p : d=n+14) (h : d≤28)
    (o : b=4153 ∨ b=4155) (u : iterar n A=b+2^14*k)
    (e : iterar d A+4=3^2*(81*k+21)) (l : 14≤peso n A) : Dos k A d := by
  have i := IntervaloVisitantes.limite n A
  refine ⟨by omega,by omega,?_⟩
  have nn : n=14 := by omega
  have e1 := completa (by omega : peso n A=n)
  rw [u,nn] at e1
  rcases o with rfl|rfl
  · left; rw [← e1]; congr 1; omega
  right; rw [← e1]; congr 1; omega

theorem desvio {k A d w m : Nat} (g : 0<k) (s : Sitio k A) (h : d≤28)
    (a : 0<w) (b : Fino w m) (e : iterar d A+m=3^w*(81*k+21)) :
    Uno k A d ∨ Dos k A d := by
  let C := 21*3^w-m
  have l := producto b
  have x : C+m=21*3^w := by unfold C; omega
  have c : C+1≤21*3^w := by have := b.1; omega
  have f : 60≤C := by
    have p := Nat.pow_le_pow_right (by decide : 0<3) a
    omega
  have y : C≠80 := by
    by_cases r : w=1
    · rw [r] at c; omega
    have p := Nat.pow_le_pow_right (by decide : 0<3) (show 2≤w by omega)
    omega
  have z : iterar d A=C+3^(w+4)*k := by
    rw [Nat.mul_add,Nat.mul_comm _ 21] at e
    rw [Nat.pow_add,show 3^4=81 by decide,Nat.mul_assoc]
    omega
  obtain ⟨n,D,p,r⟩ := sufijo (bajo g s c f y h z)
  have t : iterar D (iterar n A)=C+3^(peso D (iterar n A))*k := by
    rw [r,← sumar,← p,z]
  obtain ⟨B,_,u,v,q⟩ := quitar (by omega : 0<C) t
  have i := IntervaloVisitantes.limite n A
  obtain ⟨j,j1,j2⟩ := cotas (by omega : peso n A+D≤28)
    (tope g s (by omega))
  rcases TablaMolde.clasificar j a b x v (q.trans r) with ⟨rfl,rfl,o,t1⟩|⟨rfl,rfl,rfl,o⟩
  · exact Or.inl (salidaUno g s p o t1 u e (j1 o))
  exact Or.inr (salidaDos p h o u e (j2 (by decide)))

theorem clasificacion {k A i d v : Nat} (g : 0<k) (s : Sitio k A) (h : d≤28)
    (z : 81*k+21=2^i*v) (e : iterar (d+i) A=iterar i (81*k+20)) :
    iterar d A=81*k+20 ∨ Uno k A d ∨ Dos k A d := by
  have p := Triangulo.racha i (81*k+20) v z
  rw [sumar] at e
  rw [← e] at p
  obtain ⟨w,m,b,t⟩ := MoldeFino.patron p
  rw [← z] at t
  cases w with
  | zero =>
    have r := b.1
    have y := b.2.1
    exact Or.inl (by omega)
  | succ w => exact Or.inr (desvio g s h (by omega) b t)

#print axioms desvio
#print axioms clasificacion
end DesvioDerecha
