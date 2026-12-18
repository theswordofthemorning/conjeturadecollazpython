import SocioTardio

/-! Una fila con t=27 da una clase binaria en toda fecha h≥29. -/
namespace Tardio27
open Salidas Reinicios FechaImpar BandaImpar TresSitios SocioTardio
set_option maxHeartbeats 16000000
variable {n t s a u m j z : Nat}

theorem antes (base : iterar t n=3*a+2) (tam : 8*n≤9*a)
    (tr : Todo s a (4*u+2)) (an : SinPar n (3*(4*u+2)+2)) :
    ∀ i, i<t+s+2 → ¬Abre n (iterar i n) := by
  have g : n≤6*u+4 := by
    have q : a+1≤4*u+2+1 := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=s))
      rw [tr]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    omega
  obtain ⟨f,_⟩ := cita base tr
  intro i c ab
  have x := mantiene ab (t+s+1-i)
  rw [← sumar,Nat.add_sub_of_le (by omega : i≤t+s+1),f] at x
  obtain ⟨d,b⟩ := an
  rw [show 3*(3*(4*u+2)+2)+2=2*(3*(6*u+4)+1) by omega] at b
  rw [show 3*(4*u+2)+2=2*(6*u+4) by omega] at d
  rcases x with x|⟨_,_,x⟩
  · exact mitad d (by omega) g x
  rw [show (6*u+4)%3=1 by omega] at x
  exact mitad b (by omega) (by omega) x

theorem cortas (base : iterar t n=3*a+2) (tam : 8*n≤9*a) (mn : a<n) (h : 3≤n)
    (tr : Todo s a (4*u+2)) :
    (s=0 → 0<iterar (t+s+2) n ∧ iterar (t+s+2) n<n) ∧
    (s=1 → n≤iterar (t+s+2) n ∧ 0<2*u+1 ∧ 2*u+1<n ∧
      iterar 1 (2*u+1)=iterar (t+s+2) n ∧ peso 1 (2*u+1)=1) := by
  rw [(cita base tr).2.1]
  unfold Todo at tr
  constructor
  · intro e
    rw [e] at tr
    omega
  intro e
  rw [e] at tr
  simp only [iterar,peso,T]
  split <;> omega

structure Fila where
  padre : Nat
  b : Nat
  a : Nat

def N (f : Fila) (k : Nat) := f.padre+589824*(f.b+2048*k)
def socio (f : Fila) (k : Nat) := f.a+3^19*k

def bien (f : Fila) : Bool :=
  let n := N f 0
  decide (0<f.padre ∧ f.padre<589824 ∧ 2≤f.b ∧ f.b<2048 ∧
    iterar 27 n=3*f.a+2 ∧ peso 27 n=18 ∧ 8*n≤9*f.a ∧ f.a<n)

theorem alzar {f : Fila} (ok : bien f=true) (k : Nat) :
    let n := N f k
    let a := socio f k
    2^20<n ∧ 0<a ∧ a<n ∧ 8*n≤9*a ∧ iterar 27 n=3*a+2 ∧ peso 27 n=18 := by
  simp only [bien,decide_eq_true_eq] at ok
  obtain ⟨p,_,c,_,x,w,g,h⟩ := ok
  have t := Reinicios.alzar 27 (N f 0) (9*k)
  rw [x,w] at t
  have e : N f k=N f 0+2^27*(9*k) := by unfold N; omega
  dsimp only
  rw [e]
  have u : 2^20<N f 0 := by unfold N; omega
  unfold socio
  omega

def Familia (f : Fila) (s k : Nat) :=
  let n := N f k
  let a := socio f k
  0<a ∧ a<n ∧ 8*n≤9*a ∧ iterar 27 n=3*a+2 ∧
  iterar (s+2) a=iterar (29+s) n ∧ peso (s+2) a=s+1 ∧ peso (29+s) n=18+s ∧
  ∃ u, Todo s a (4*u+2) ∧ iterar (27+s) n=3*(4*u+2)+2

theorem fechas {f : Fila} (ok : bien f=true) (s : Nat) :
    ∃ k, k<2^(s+2) ∧ ∀ v, Familia f s (k+2^(s+2)*v) := by
  obtain ⟨k,c,w⟩ := salida_potencia f.a s 19
  refine ⟨k,c,?_⟩
  intro v
  obtain ⟨z,tr,h⟩ := w v
  obtain ⟨u,rfl⟩ : ∃ u, z=4*u+2 := ⟨z/4,by omega⟩
  let l := k+2^(s+2)*v
  obtain ⟨_,p,m,r,b,d⟩ := alzar ok l
  have g : Todo s (socio f l) (4*u+2) := tr
  obtain ⟨a,y,j,o⟩ := cita b g
  have q := sigue (derecha g)
  have e : iterar (27+s) (N f l)=3*(4*u+2)+2 := by rw [sumar,b,q.1]
  have z : peso (29+s) (N f l)=18+s := by
    rw [show 29+s=27+s+1+1 by omega,peso_ultimo,a,peso_ultimo,e,junta,d,b,q.2]
    omega
  exact ⟨p,m,r,b,by rw [show 29+s=27+s+2 by omega]; exact j.trans y.symm,o,z,u,g,e⟩

end Tardio27
#print axioms Tardio27.antes
#print axioms Tardio27.cortas
#print axioms Tardio27.fechas
