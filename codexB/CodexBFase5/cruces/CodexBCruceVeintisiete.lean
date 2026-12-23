import CodexBOncePasosDeV

/- Codex B · La llegada del mayor a la V del menor. Todos
   los pares de padres tienen las mismas precisiones de índice. -/
namespace CodexBCruceVeintisiete
open Salidas (T iterar sumar)
open Reinicios (alzar peso)
open CodexBArranque (Padre P traslada)
open CodexBCincoPuertas (ancho)
open CodexBNudoDeV (En dentro origen)
open CodexBUltimoBrazo (V)
open CodexBOncePasosDeV (sirve elige sufijo peso_maximo final)
open CodexBResiduoTrazo (tamano avanza)
open CodexBAjusteEnlace (Enlace rectangulo)
open CodexBNudoCorto (ajusta)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s y x i j k q : ℕ}

def por (r s q y x : ℕ) := En r y ∧ En s x ∧
    (∃ j, iterar 16 y=q+2048*j) ∧ iterar 27 y=V x

def puente (r s : ℕ) := por r s (sufijo (peso 16 r) (s%9))

theorem peso_total (h : En r y) (g : sirve (peso 16 r) q (V s%27))
    (a : iterar 16 y=q+2048*j) : peso 27 y=18 := by
  have p : peso 16 y=peso 16 r := by rw [origen h,traslada _ le_rfl]
  rw [show 27=16+11 by rfl,Cota.sumaPeso,p,a,(alzar 11 q j).2]
  exact g.2.1

theorem inicia (h : Padre r) (g : sirve (peso 16 r) q (V s%27)) :
    ∃ k<2048, ∃ j, iterar 16 (P r k)=q+2048*j ∧
    iterar 27 (P r k)<27*3^17 ∧ iterar 27 (P r k)%27=V s%27 := by
  have t : iterar 16 r<3^(2+peso 16 r) := by
    rw [add_comm,pow_add]
    exact tamano (b:=3^2) (CodexBTachaPadres.padres.2 r h).2
  obtain ⟨k,l,j,_,e⟩ := rectangulo (Nat.Coprime.pow (2+peso 16 r) 11
    (by decide : Nat.Coprime 3 2)) (by positivity) (by positivity) t g.1
  have a : iterar 16 (P r k)=q+2048*j := (avanza r 16 2 k).1.trans e
  refine ⟨k,l,j,a,?_,?_⟩
  · have f := (CodexBTachaPadres.padres.2 r h).2
    have z := tamano (J:=27) (b:=9) (r:=P r k) (by unfold P;omega)
    rw [peso_total (dentro h k) g a] at z
    exact z
  rw [show 27=16+11 by rfl,sumar,a]
  apply final g (ancho (dentro h k)).2
  intro b
  rw [←a]
  exact peso_maximo (by rw [traslada _ le_rfl,b])

theorem construye (h : Padre r) (f : Padre s) (g : sirve (peso 16 r) q (V s%27)) :
    Enlace r s 27 17 (por r s q) := by
  obtain ⟨k,l,j,a,b,c⟩ := inicia h g
  have d : V s<27*2^16 := by have := (CodexBTachaPadres.padres.2 s f).2;rw [V];omega
  obtain ⟨u,m,v,e,t⟩ := ajusta b d c
  refine ⟨k+2048*u,by omega,v,e,fun n=>⟨dentro h _,dentro f _,?_,?_⟩⟩
  · let w := u+2^16*n
    refine ⟨j+3^(2+peso 16 r)*w,?_⟩
    have tr (i : ℕ) : iterar 16 (P r i)=iterar 16 r+3^(2+peso 16 r)*i := (avanza r 16 2 i).1
    rw [tr] at a
    rw [tr,show k+2048*u+2^27*n=k+2048*w by unfold w;ring,mul_add,←add_assoc,a]
    ring
  have b : P r (k+2048*u+2^27*n)=P r k+2^27*(9*(u+2^16*n)) := by unfold P;ring
  rw [b,(alzar 27 _ _).1,peso_total (dentro h k) g a,←t]
  ring

theorem todos (h : Padre r) (f : Padre s) : Enlace r s 27 17 (puente r s) :=
  construye h f (elige h f)

end CodexBCruceVeintisiete
#print axioms CodexBCruceVeintisiete.peso_total
#print axioms CodexBCruceVeintisiete.inicia
#print axioms CodexBCruceVeintisiete.construye
#print axioms CodexBCruceVeintisiete.todos
