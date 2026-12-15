/- Si los niveles del centro y superiores están excluidos en el corte
   fijo, una visita posterior cuesta al menos tres unidades en la suma. -/
import SumaSalida
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3500000
attribute [local irreducible] iterar peso T

def SinAltos (n : Nat) := ∀ R, 12≤R → R≤18 → ¬admite28 n R

def SinAnteriores (n K : Nat) := ∀ R, 12<R+K → R≤18 → ¬admite28 n R

theorem costeNivel {n s q h u y K : Nat} (lo : 11≤peso 16 n)
    (a : SinAnteriores n K) (x : iterar 16 n+1=2^s*q) (o : q%2=1)
    (hh : 0<h) (hs : 4*(h-u)+17≤s)
    (c : 3^(s+u)*q≤2^h*(y+1) ∧ 2^h*(y+1)≤3^(s+u)*q+3^h)
    (v : Listo n (16+s+h) (peso 16 n+2+s+u) y) :
    3^(s+u)*q+3^(u+K)≤2^h*(y+1) := by
  obtain ⟨m,J,mp,ml,al⟩ := v
  have hp : 13≤peso 16 n+2 := by omega
  obtain ⟨j,d⟩ := Nat.exists_eq_add_of_le (relojMinimo hp hs al.2.2)
  rw [Nat.add_comm] at d
  subst J
  let w := peso h (iterar j m)
  let L := s+u-w
  have f : w≤h := cantidad _ _
  have hl : 1≤L ∧ L+w=s+u := by unfold L; omega
  obtain ⟨r,b⟩ := objetivo hp hs c (rfl : peso h (iterar j m)=w) al
  change iterar j m+1=3^L*q at r
  change Alcanza (16+s) (peso 16 n+2+L) (3^L*q-1) m j at b
  have k := largoExponente b
  have z := (comprime lo x (by omega) (by omega) hl.1).mp ⟨m,j,mp,ml,b⟩
  have j1 : L+K≤s := Nat.le_of_not_gt (fun l => a _ (by omega) (by omega) z)
  have t : iterar j m%2=0 := by
    have b := congrArg (fun t => t%2) r
    rw [Nat.mul_mod,imparTres,o] at b
    omega
  have g := (primeraPar t hh).1
  have l := datosSuma h (iterar j m)
  have i : iterar h (iterar j m)=y := by rw [←Salidas.sumar,al.1]
  rw [i,r,←Nat.mul_assoc,←Nat.pow_add,show peso h (iterar j m)+L=s+u by
    change w+L=s+u; omega] at l
  have e := Nat.pow_le_pow_right (n:=3) (by decide) (show u+K≤w by omega)
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans e g) _) (Nat.le_of_eq l.symm)

theorem barreraNivel {n s q h x K : Nat} (lo : 11≤peso 16 n)
    (a : SinAnteriores n K) (r : iterar 16 n+1=2^s*q) (o : q%2=1)
    (c : x+1=3^s*q) (hh : 0<h) (hs : 4*(h-peso h x)+17≤s)
    (b : sumaSalida h x<3^(peso h x+K)) :
    let H := 16+s+h
    let P := peso 16 n+2+s+peso h x
    let y := iterar h x
    ¬ Listo n H P y ∧ ¬ Listo n H (P+1) (3*y+1) ∧ ¬ Listo n H (P+1) (3*y+2) := by
  have t : x%2=0 := by
    have d := congrArg (fun z => z%2) c
    rw [Nat.mul_mod,imparTres,o] at d
    omega
  have u := primeraPar t hh
  have g := datosSuma h x
  rw [c,←Nat.mul_assoc,←Nat.pow_add,Nat.add_comm (peso h x) s] at g
  have l : 3^(s+(peso h x+1))*q=3*(3^(s+peso h x)*q) := by
    rw [←Nat.add_assoc,Nat.pow_succ',Nat.mul_assoc]
  have f : 2^h*(3*iterar h x+2+1)=3*(2^h*(iterar h x+1)) := by
    rw [show 3*iterar h x+2+1=3*(iterar h x+1) by omega,Nat.mul_left_comm]
  have e : 2^h*(3*iterar h x+1+1)+2^h=2^h*(3*iterar h x+2+1) := by
    rw [show 3*iterar h x+2+1=3*iterar h x+1+1+1 by omega,Nat.mul_add _ (3*iterar h x+1+1) 1,Nat.mul_one]
  dsimp only
  constructor
  · intro v
    have := costeNivel lo a r o hh hs (by constructor <;> omega) v
    omega
  · rw [Nat.add_assoc (peso 16 n+2+s)]
    have z : 4*(h-(peso h x+1))+17≤s := by omega
    have d : 3^(peso h x+1+K)=3*3^(peso h x+K) := by
      rw [show peso h x+1+K=peso h x+K+1 by omega,Nat.pow_succ']
    constructor <;> intro v
    · have pos := Nat.two_pow_pos h
      have := costeNivel lo a r o hh z (y:=3*iterar h x+1) (by constructor <;> omega) v
      omega
    · have := costeNivel lo a r o hh z (by constructor <;> omega) v
      omega

theorem barrera {n s q h x : Nat} (lo : 11≤peso 16 n)
    (a : SinAltos n) (r : iterar 16 n+1=2^s*q) (o : q%2=1)
    (c : x+1=3^s*q) (hh : 0<h) (hs : 4*(h-peso h x)+17≤s)
    (b : sumaSalida h x<3^(peso h x+1)) :
    let H := 16+s+h
    let P := peso 16 n+2+s+peso h x
    let y := iterar h x
    ¬ Listo n H P y ∧ ¬ Listo n H (P+1) (3*y+1) ∧ ¬ Listo n H (P+1) (3*y+2) := by
  exact barreraNivel (K:=1) lo (fun R l u => a R (by omega) u) r o c hh hs b

#print axioms costeNivel
#print axioms barreraNivel
#print axioms barrera
end RamaImpar
