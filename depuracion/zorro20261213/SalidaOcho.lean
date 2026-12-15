/- Tras una racha de impares a partir del corte 16. El reloj de la salida
   depende del origen. La reunión posterior se comprueba en 21 pasos de T. -/
import RamaFamilias
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 1800000
attribute [local irreducible] iterar peso T

theorem unos {s x q : Nat} (h : x+1=2^s*q) : iterar s x+1=3^s*q := by
  simpa only [Nat.one_mul] using repetir vuelta1 s x q h

theorem techo (i n : Nat) : 2^i*(iterar i n+1) ≤ 3^i*(n+1) := by
  induction i generalizing n with
  | zero => simp [iterar]
  | succ i ih =>
    have t : 2*(T n+1)≤3*(n+1) := by unfold T; split <;> omega
    have u := Nat.mul_le_mul_left 2 (ih (T n))
    rw [← Nat.mul_assoc,← Nat.pow_succ',← Nat.mul_assoc, Nat.mul_comm 2 (3^i),
        Nat.mul_assoc] at u
    rw [iterar,Nat.pow_succ 3,Nat.mul_assoc (3^i)]
    exact Nat.le_trans u (Nat.mul_le_mul_left _ t)

theorem conPar (i n : Nat) :
    2^(i+1) ∣ n+1 ∨ 2^(i+1)*(iterar (i+1) n+1) ≤ 3^i*(n+2) := by
  induction i generalizing n with
  | zero =>
    simp only [iterar, Nat.pow_zero, Nat.one_mul]
    unfold T
    split <;> omega
  | succ i ih =>
    by_cases e : n%2=0
    · right
      have t : 2*(T n+1)=n+2 := by unfold T; rw [if_pos e]; omega
      have u := Nat.mul_le_mul_left 2 (techo (i+1) (T n))
      rw [← Nat.mul_assoc,← Nat.pow_succ',← Nat.mul_assoc, Nat.mul_comm 2 (3^(i+1)),
          Nat.mul_assoc, t] at u
      rw [iterar]
      exact u
    · have t : 2*(T n+1)=3*(n+1) := by unfold T; rw [if_neg e]; omega
      rcases ih (T n) with d|a
      · left
        have x : Nat.Coprime (2^(i+1+1)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
        apply x.dvd_of_dvd_mul_left
        rw [← t, Nat.pow_succ']
        exact Nat.mul_dvd_mul_left 2 d
      · right
        have u := Nat.mul_le_mul_left 2 a
        rw [← Nat.mul_assoc, ← Nat.pow_succ',← Nat.mul_assoc, Nat.mul_comm 2 (3^i),
            Nat.mul_assoc] at u
        rw [iterar,Nat.pow_succ 3,Nat.mul_assoc (3^i)]
        exact Nat.le_trans u (Nat.mul_le_mul_left _ (by omega))

theorem vecinoOcho {n z : Nat} (hn : 5≤n) (hz : 2≤z)
    (a : iterar 16 n+1=256*z) :
    ∃ m j, 0<m ∧ m<n ∧ iterar j m+1=z := by
  rcases conPar 15 n with ⟨b,hb⟩|e
  · have l : 3^16*b=256*z := (unos hb).symm.trans a
    have d := (show Nat.Coprime 256 (3^16) by decide).dvd_of_dvd_mul_left
      (show 256 ∣ 3^16*b from ⟨z,l⟩)
    obtain ⟨v,hv⟩ := d
    have c : z=3^16*v := by omega
    refine ⟨2^16*v-1,16,by omega,by omega,?_⟩
    exact (unos (by omega : 2^16*v-1+1=2^16*v)).trans c.symm
  · change 2^16*(iterar 16 n+1) ≤ 3^15*(n+2) at e
    refine ⟨z-1,0,by omega,by omega,?_⟩
    rw [iterar]
    omega

theorem parejaOcho (t : Nat) :
    iterar 21 (2079340+2^21*t) = iterar 21 (3^8*(2079341+2^21*t)-1) := by
  have h : 3^8*(2079341+2^21*t)-1 = 13642556300 + 2^21*(3^8*t) := by omega
  rw [h,(alzar 21 _ t).1,(alzar 21 _ (3^8*t)).1]
  have v : iterar 21 2079340=175643 ∧ peso 21 2079340=11 ∧
      iterar 21 13642556300=175643 ∧ peso 21 13642556300=3 := by decide +kernel
  rw [v.1,v.2.1,v.2.2.1,v.2.2.2]
  omega

theorem salidaOcho {n d q t : Nat} (hn : 5≤n)
    (a : iterar 16 n+1=2^(8+d)*q) (b : 3^d*q=2079341+2^21*t) :
    ∃ m j, 0<m ∧ m<n ∧ iterar (16+(8+d)+21) n=iterar (j+d+21) m := by
  have pos : 0<q := by
    cases q with
    | zero => simp at b; omega
    | succ => omega
  have z : 2≤2^d*q := by
    cases d with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at b ⊢; omega
    | succ i =>
      rw [Nat.pow_succ',Nat.mul_assoc]
      have : 0<2^i*q := Nat.mul_pos (Nat.two_pow_pos _) pos
      omega
  have c := a
  rw [Nat.pow_add,Nat.mul_assoc] at c
  obtain ⟨m,j,p,l,e⟩ := vecinoOcho hn z c
  have m1 := unos e
  have n1 := unos a
  rw [Nat.pow_add,Nat.mul_assoc,b] at n1
  rw [b] at m1
  refine ⟨m,j,p,l,?_⟩
  rw [Salidas.sumar _ 21,Salidas.sumar 16,Salidas.sumar _ 21 m,Salidas.sumar j,
      show iterar (8+d) (iterar 16 n)=3^8*(2079341+2^21*t)-1 by omega,
      show iterar d (iterar j m)=2079340+2^21*t by omega]
  exact (parejaOcho t).symm

#print axioms techo
#print axioms conPar
#print axioms vecinoOcho
#print axioms parejaOcho
#print axioms salidaOcho
end RamaImpar
