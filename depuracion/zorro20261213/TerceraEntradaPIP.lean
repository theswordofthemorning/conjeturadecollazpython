/- Tras PI la primera oportunidad de visita en el paso siguiente
   sólo se realiza al leer P con un único impar previo tras PIPI. -/
import NueveMasDiez
import ParTerna
namespace RamaImpar.PIP
open Salidas Reinicios AlturaVecinas Tardia
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000
attribute [local irreducible] iterar peso T

theorem necesitaNueve {n h p q : Nat} (pos : 0<n)
    (x : iterar h n=4*q+2) (w : peso h n+2=p)
    (l : 9*2^(h+1)<3^p) (no : ¬Directa n (h+2))
    (im : iterar (h+2) n%2=1) (v : Directa n (h+3)) :
    Listo n h (p+1+1) (9*iterar h n+10) := by
  have a := parImpar _ _ x
  have y : iterar (h+2) n=3*q+2 := by rw [Salidas.sumar,a.1]
  have g : peso (h+2) n+2=p+1 := by rw [sumaPesos,a.2]; omega
  have u : 2*iterar (h+3) n=3*iterar (h+2) n+1 := by
    rw [(ultimo (h+2) n).1,T,if_neg (by omega)]
    omega
  obtain ⟨m,j,mp,mn,t⟩ := (directaListo pos _).mp v
  rw [(ultimo (h+2) n).2,im,show peso (h+2) n+1+2=p+1+1 by omega] at t
  have b : 9*2^(h+2+1)<3^(p+1+1) := by
    rw [Nat.pow_succ 2 (h+2),Nat.pow_succ 2 (h+1),Nat.pow_succ 3 (p+1),Nat.pow_succ 3 p]
    omega
  obtain ⟨i,_,c⟩ := dosEntradas t b u
  rcases c with c|c
  · apply False.elim
    apply no
    apply daDirecta
    rw [g]
    exact ⟨m,i,mp,mn,c⟩
  have r : 9*2^(h+1+1)<3^(p+1+1) := by rw [Nat.pow_succ 2 (h+2)] at b; omega
  obtain ⟨k,_,d⟩ := soloPar c r (by omega)
  have r1 : 9*2^(h+1)<3^(p+1+1) := by rw [Nat.pow_succ 2 (h+1)] at r; omega
  obtain ⟨i',_,z⟩ := dosEntradas d r1
    (by omega : 2*(2*(2*iterar (h+3) n))=3*(3*iterar h n+3)+1)
  rcases z with z|z
  · obtain ⟨e,_,cost⟩ := z
    have v0 : 0<peso i' m := by
      by_cases o : peso i' m=0
      · rw [o,Nat.sub_zero,Nat.pow_succ 3 p] at cost
        have := Nat.le_mul_of_pos_left (3^p*3) (Nat.two_pow_pos i')
        rw [Nat.pow_succ 2 h] at l
        omega
      · omega
    have := sinTres v0
    omega
  rw [show 2*(2*(2*iterar (h+3) n))=9*iterar h n+10 by omega] at z
  exact ⟨m,i',mp,mn,z⟩

theorem reglaPI {b k t s q : Nat} (f : ladoSolo (b,k)=true) (c : cortas (b,k)=true)
    (d : 2^(1+s)∣iterar 20 (b+9*2^20*t)+1)
    (x : iterar (21+s) (b+9*2^20*t)=4*q+2) :
    let n := b+9*2^20*t
    Directa n (24+s) ↔ s=0 ∧ iterar (23+s) n%2=0 := by
  dsimp only
  let n := b+9*2^20*t
  obtain ⟨pos,w,r,_,l⟩ := datos f t
  have u : peso (21+s) n+2=16+s := by
    unfold n
    rw [show 21+s=20+(1+s) by omega,sumaPesos,w,pesoUnos d]
    omega
  have a := parImpar _ _ x
  have y : iterar (23+s) n=3*q+2 := by
    unfold n
    rw [show 23+s=21+s+2 by omega,Salidas.sumar,a.1]
  have g : peso (23+s) n+2=17+s := by
    rw [show 23+s=21+s+2 by omega,sumaPesos,a.2]
    omega
  have no := plazoPI f d x
  by_cases par : iterar (23+s) n%2=0
  · have e : iterar (23+s) n+1=3*(q+1) := by omega
    rw [show 24+s=23+s+1 by omega,cierraPar pos e (by omega),or_iff_right no]
    unfold RelojCero
    rw [(ultimo (23+s) _).2,par,Nat.add_zero,g]
    constructor
    · rintro ⟨_,co⟩
      refine ⟨?_,rfl⟩
      cases s with
      | zero => rfl
      | succ i =>
        rw [show 23+i.succ+1=25+i by omega,show 17+i.succ=18+i by omega,Nat.pow_add 3 18,Nat.pow_add 2 25] at co
        have := Nat.pow_le_pow_left (by decide : 2≤3) i
        have := Nat.two_pow_pos i
        omega
    · rintro ⟨rfl,_⟩
      constructor
      · change iterar (23+1) n<n
        change iterar 23 n%2=0 at par
        change iterar 23 n=3*q+2 at y
        have o := (racha _ _).mpr d 0 (by decide)
        rw [iterar] at o
        change iterar 20 n%2=1 at o
        change iterar (20+1) n=4*q+2 at x
        rw [(ultimo 20 _).1,T,if_neg (by omega)] at x
        rw [(ultimo 23 _).1,T,if_pos par]
        unfold n at *
        omega
      · decide
  · have im : iterar (23+s) n%2=1 := by omega
    constructor
    · intro z
      rw [show 23+s=21+s+2 by omega] at no im
      rw [show 24+s=21+s+3 by omega] at z
      have bad := necesitaNueve pos x u (coste s) no im z
      rw [show 16+s+1+1=18+s by omega] at bad
      exact False.elim (descartaNueve f c d bad)
    · exact fun h => False.elim (par h.2)

#print axioms necesitaNueve
#print axioms reglaPI
end RamaImpar.PIP
