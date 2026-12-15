/- Si X es 15 módulo 64, el nivel uno se lee con seis pasos.
   La condición X≤2n vale sobre el sitio del mismo origen n. -/
import AlturaEnPie
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2300000

theorem quinceSesenta (q : Nat) :
    iterar 6 (15+64*q)=20+81*q ∧ iterar 5 (7+32*q)=20+81*q := by
  rw [show 64=2^6 by decide,show 32=2^5 by decide,(alzar 6 15 _).1,(alzar 5 7 _).1]
  have b : iterar 6 15=20 ∧ peso 6 15=4 ∧ iterar 5 7=20 ∧ peso 5 7=4 := by decide
  rw [b.1,b.2.1,b.2.2.1,b.2.2.2]
  exact ⟨rfl,rfl⟩

theorem lecturaQuince {h n : Nat} (a : iterar h n%64=15) (b : iterar h n≤2*n) :
    ∃ m, 0<m ∧ m<n ∧ iterar (h+6) n=iterar 5 m := by
  let q := iterar h n/64
  have e : iterar h n=15+64*q := by unfold q; omega
  refine ⟨7+32*q,by omega,by omega,?_⟩
  rw [Salidas.sumar,e,(quinceSesenta q).1,(quinceSesenta q).2]

theorem claseQuince {r h : Nat} (p : 0<r) (e : Firme r h)
    (v : iterar h r≤2*r) (l : 3^peso h r≤2^(h+1)) :
    ∃ i, i<64 ∧ Adelanto (r+9*2^h*i) (h+6) ∧ ∀ t,
      iterar h (r+9*2^h*(i+64*t))%64=15 := by
  obtain ⟨i,b,u⟩ := elegirCifra (iterar h r) 15 (3^(peso h r+2)) 6 (imparTres _)
  have par (t : Nat) : iterar h (r+9*2^h*(i+64*t))%64=15 := by
    rw [(alzarNueve h r _).1]
    exact u t
  refine ⟨i,b,?_,par⟩
  let n := r+9*2^h*i
  have eq : iterar h n%64=15 := by simpa [n] using par 0
  have c : iterar h n≤2*n := by
    unfold n
    rw [(alzarNueve h r _).1,Nat.pow_add]
    have t := Nat.mul_le_mul_right i (Nat.mul_le_mul_right 9 l)
    rw [Nat.pow_succ] at t
    rw [Nat.mul_assoc _ 9 i] at t
    rw [show 3^peso h r*3^2*i=3^peso h r*(9*i) by rw [Nat.mul_assoc],
        show 9*2^h*i=2^h*(9*i) by ac_rfl]
    rw [show 2^h*2*9*i=2*(2^h*(9*i)) by ac_rfl] at t
    omega
  let m := 7+32*(iterar h n/64)
  have forma : iterar h n=15+64*(iterar h n/64) := by omega
  have g : Directa n (h+6) := by
    apply daDirecta
    refine ⟨m,5,by unfold m; omega,by unfold m; omega,?_⟩
    unfold Alcanza
    rw [Salidas.sumar,sumaPesos,forma]
    unfold m
    rw [(quinceSesenta _).1,(quinceSesenta _).2,
        show 64=2^6 by decide,show 32=2^5 by decide,(alzar 6 15 _).2,(alzar 5 7 _).2]
    have a : peso 6 15=4 ∧ peso 5 7=4 := by decide
    rw [a.1,a.2,show peso h n+4+2-4=peso h n+2 by omega, Nat.pow_add,Nat.pow_add 2 h]
    unfold n
    rw [(alzarNueve h r _).2]
    rw [Nat.pow_succ] at l
    exact ⟨rfl,by omega,by omega⟩
  apply esperaFirme (by unfold n; omega) _ g
  have a : iterar h n+1=2^4*(1+4*(iterar h n/64)) := by omega
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.add_assoc] using
    alargarFirme e (s:=4) (l:=2) (u:=i) (by decide) a 0

#print axioms lecturaQuince
#print axioms claseQuince
end RamaImpar
