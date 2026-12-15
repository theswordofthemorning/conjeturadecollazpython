/- Criterio necesario y suficiente tras cualquier palabra de salida
   con un número acotado de pares. -/
import Disponibilidad
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

theorem largoExponente {m j p h y : Nat} (v : Alcanza h p y m j) :
    p≤h+3 ∧ j≤h+3 := by
  obtain ⟨_,w,c⟩ := v
  have a := cantidad j m
  have d := Nat.mul_le_mul_left (2^j) (Nat.pow_le_pow_left (by decide : 2≤3) (p-peso j m))
  rw [←Nat.pow_add] at d
  have z := Nat.le_trans d c
  have r : j+(p-peso j m)<h+4 := by
    apply Nat.lt_of_not_ge
    intro b
    have f := Nat.pow_le_pow_right (n:=2) (by decide) b
    rw [Nat.pow_add] at f
    have := Nat.two_pow_pos h
    omega
  omega

theorem ceroFijo (j : Nat) : iterar j 0=0 := by
  induction j with
  | zero => rw [iterar]
  | succ j ih => rw [iterar,show T 0=0 by unfold T; decide,ih]

def Coincide (n s q x h L : Nat) : Prop :=
  let y := 3^L*q-1
  L≤s+6 ∧ s≤L+(h-peso h x) ∧
  admite28 n (L-(s-12)) ∧
  iterar h y=iterar h x ∧ L+peso h y=s+peso h x

theorem criterio {n s q x h : Nat} (lo : 11≤peso 16 n)
    (r : iterar 16 n+1=2^s*q) (c : x+1=3^s*q)
    (hs : 4*(h-peso h x)+17≤s) :
    Directa n (16+s+h) ↔ ∃ L, Coincide n s q x h L := by
  have hq : 0<q := by
    cases q with
    | zero => rw [Nat.mul_zero] at c; omega
    | succ => omega
  have e : iterar (16+s) n=x := by
    have f := unos r
    rw [←Salidas.sumar] at f
    omega
  have t : iterar (16+s+h) n=iterar h x := by rw [Salidas.sumar,e]
  have w : peso (16+s+h) n+2=peso 16 n+2+s+peso h x := by
    rw [sumaPesos,e,sumaPesos,pesoUnos (show 2^s ∣ iterar 16 n+1 from ⟨_,r⟩)]
    omega
  constructor
  · intro a
    obtain ⟨m,J,l,v⟩ := directaOrigen a
    rw [w,t] at v
    obtain ⟨j,eq,g,z⟩ := rigidez (by omega : 13≤peso 16 n+2) hs c v
    let L := s+peso h x-peso h (iterar j m)
    change iterar j m+1=3^L*q at g
    change Alcanza (16+s) (peso 16 n+2+L) (3^L*q-1) m j at z
    have f := cantidad h (iterar j m)
    have d : 1≤L ∧ s≤L+(h-peso h x) ∧ L+peso h (iterar j m)=s+peso h x := by
      unfold L
      omega
    have k := largoExponente z
    have pm : 0<m := by
      by_cases b : m=0
      · rw [b,ceroFijo] at g
        have u := Nat.mul_le_mul_right q (Nat.pow_le_pow_right (n:=3) (by decide) d.1)
        omega
      · omega
    have b := (comprime lo r hq (by omega) d.1).mp ⟨m,j,pm,l,z⟩
    refine ⟨L,?_⟩
    unfold Coincide
    dsimp only
    refine ⟨by omega,d.2.1,b,?_,?_⟩
    · rw [←z.1,←Salidas.sumar,←eq,v.1]
    · rw [←z.1]; exact d.2.2
  · rintro ⟨L,b⟩
    unfold Coincide at b
    obtain ⟨_,hl,a,f,g⟩ := b
    have z := (comprime lo r hq (by omega) (L:=L) (by omega)).mpr a
    have u := sigueListo z h
    rw [f, Nat.add_assoc (peso 16 n+2),g,←Nat.add_assoc,←w,←t] at u
    exact daDirecta u

#print axioms largoExponente
#print axioms ceroFijo
#print axioms criterio
end RamaImpar
