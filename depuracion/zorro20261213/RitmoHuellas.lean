/- Una cota común para las fechas en que puede crecer la huella.
   El potencial empaqueta 256 cifras en base ocho, de menor a mayor. -/
import SinSaltosHuellas
namespace RitmoHuellas
open Salidas TerminalesHuella RedHuellas FechasTerminales OrdenHuellas
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def posible (x : Nat) :=
  if x%16=11 ∨ x%32=23 ∨ x%256=51 ∨ x%256=115 ∨ x%256=147 ∨ x%256=243 then 1 else 0

def potencial (x : Nat) :=
  (191047577652244800365035109855049467714376398027226187265801394298373965136798108353211406934250294310335013724553779743634859179645491931866734414498852991147296250776279872829141765981974252994840941683866699366944463074099200 / 8^(x%256))%8

theorem tabla : ∀ i : Fin 512, potencial i.val≤4 ∧
    3*posible i.val + potencial (T i.val) ≤ 1+potencial i.val := by
  decide +kernel

theorem paso (x : Nat) : potencial x≤4 ∧
    3*posible x + potencial (T x) ≤ 1+potencial x := by
  have p : (T (x%512))%256=(T x)%256 := by
    unfold T; split <;> split <;> omega
  have q : posible (x%512)=posible x := by
    unfold posible; split <;> split <;> omega
  have r := tabla ⟨x%512,by omega⟩
  change potencial (x%512)≤4 ∧
    3*posible (x%512) + potencial (T (x%512)) ≤ 1+potencial (x%512) at r
  rw [q] at r
  unfold potencial at r ⊢
  rw [p, show x%512%256=x%256 by omega] at r
  exact r

theorem condicion {a : Nat} (h : 0<a) (u : Nueva a) : posible a=1 := by
  unfold posible
  rcases necesaria h u with v|v|⟨k,rfl,q⟩
  · split <;> omega
  · split <;> omega
  have := ocho (by omega) q
  split <;> omega

def cuenta (x : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => posible x + cuenta (T x) d

theorem reserva (x d : Nat) : 3*cuenta x d ≤ d+potencial x := by
  induction d generalizing x with
  | zero => simp [cuenta]
  | succ d ih =>
    rw [cuenta]
    have := ih (T x)
    have := (paso x).2
    omega

theorem limite (x d : Nat) : 3*cuenta x d ≤ d+4 := by
  have := reserva x d
  have := (paso x).1
  omega

theorem cambio {B : Nat → Prop} {x i : Nat} (u : 0<x)
    (g : Huella B x i ≠ Huella B x (i+1)) : posible (iterar i x)=1 := by
  apply condicion (positivo u i)
  apply Classical.byContradiction
  intro f
  apply g
  apply funext
  intro t
  apply propext
  constructor
  · rintro (p|⟨j,h,w⟩)
    · exact .inl p
    exact .inr ⟨j,by omega,w⟩
  rintro (p|⟨j,h,w⟩)
  · exact .inl p
  by_cases q : j≤i
  · exact .inr ⟨j,q,w⟩
  rw [show j=i+1 by omega,sumar i 1] at w
  exact .inr ⟨i,by omega,Classical.byContradiction fun e => f ⟨t,w,e⟩⟩

end RitmoHuellas
#print axioms RitmoHuellas.tabla
#print axioms RitmoHuellas.cambio
#print axioms RitmoHuellas.limite
