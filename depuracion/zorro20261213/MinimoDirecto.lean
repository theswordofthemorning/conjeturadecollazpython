/- Una vez leída la primera entrada par tras el tercer corte, tampoco
   cabe una visita directa. El sitio final sólo tiene preimagen par. -/
import EsperaVeintinueve
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2000000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem sinCero {s a p : Nat} (hs : 109≤s) (hp : 13≤p) :
    9*2^(16+s+29+a+1)<3^(p+s+6+a) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  have x := Nat.pow_le_pow_left (by decide : 2≤3) (b+a)
  have y := Nat.mul_lt_mul_of_pos_right (by decide : 9*2^155<3^128) (Nat.two_pow_pos (b+a))
  rw [show 16+(109+b)+29+a+1=155+(b+a) by omega,Nat.pow_add,←Nat.mul_assoc]
  have z := Nat.pow_le_pow_right (n:=3) (by decide)
    (show 128+(b+a)≤p+(109+b)+6+a by omega)
  rw [Nat.pow_add 3 128] at z
  exact Nat.lt_of_lt_of_le y (Nat.le_trans (Nat.mul_le_mul_left _ x) z)

theorem retroPar {h p m j x : Nat} (a : x%3=2) (e : x%2=0)
    (z : 9*2^(h+1)<3^p) (c : Alcanza (h+1) p (T x) m j) :
    ∃ i, Alcanza h p x m i := by
  obtain ⟨l,w,b⟩ := c
  cases j with
  | zero =>
    simp only [peso,Nat.sub_zero,Nat.pow_zero,Nat.one_mul] at b
    omega
  | succ j =>
    rw [(ultimo j m).1] at l
    rw [(ultimo j m).2] at w b
    have y : 2*T x=x := by unfold T; rw [if_pos e]; omega
    rcases marcha (iterar j m) with ⟨u,r⟩|⟨u,r⟩
    · rw [u,Nat.add_zero (peso j m),Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ _ h] at b
      exact ⟨j,by omega,by omega,by omega⟩
    · omega

theorem pesosCentro {n s d q t a : Nat}
    (sd : s=9+d) (x : iterar 16 n+1=2^s*q) (b : 3^d*q=288248217+2^29*t)
    (r : 2^a ∣ 7703991+3^15*t) :
    peso (16+s+29+a) n=peso 16 n+s+6+a ∧
    iterar (16+s+29) n+1=7703991+3^15*t := by
  have g := unos x
  rw [←Salidas.sumar] at g
  have z : iterar (16+s) n+1=3^9*(3^d*q) := by
    rw [g,show 3^s=3^9*3^d by rw [sd,Nat.pow_add],Nat.mul_assoc]
  have y : iterar (16+s+29) n+1=7703991+3^15*t := by
    rw [Salidas.sumar,show iterar (16+s) n=3^9*(3^d*q)-1 by omega,(terna29 b).2.1]
  have m : (iterar (16+s) n+1)%2^29=474728107 := by rw [z,b]; omega
  have j := (conserva29 m (by decide)).1.trans sitio29.1
  rw [←y] at r
  rw [sumaPesos (16+s+29),pesoUnos r,sumaPesos (16+s),j,sumaPesos 16,pesoUnos
    (show 2^s ∣ iterar 16 n+1 from ⟨q,x⟩)]
  exact ⟨rfl,y⟩

theorem minimo29 {n s d q t a z : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (hs : 109≤s) (sd : s=9+d)
    (x : iterar 16 n+1=2^s*q) (b : 3^d*q=288248217+2^29*t)
    (r : 7703991+3^15*t=2^a*z) (o : z%2=1) :
    ∀ h<16+s+29+a+2, ¬ Directa n h := by
  intro h hh v
  have u := avanza v (16+s+29+a+1-h)
  rw [Nat.add_sub_of_le (by omega : h≤16+s+29+a+1)] at u
  obtain ⟨m,j,y,al⟩ := directaOrigen u
  have div : 2^a ∣ 7703991+3^15*t := ⟨z,r⟩
  obtain ⟨w,c⟩ := pesosCentro sd x b div
  have l := unos (c.trans r)
  rw [←Salidas.sumar] at l
  have e : iterar (16+s+29+a) n%2=0 := by
    have g := congrArg (fun i => i%2) l
    rw [Nat.mul_mod,imparTres,o] at g
    omega
  have f : iterar (16+s+29+a) n%3=2 := by
    have g : 3 ∣ 2^a*z := ⟨2567997+3^14*t,by omega⟩
    have h : Nat.Coprime 3 (2^a) := (by decide : Nat.Coprime 3 2).pow_right _
    have u := Nat.dvd_mul_left_of_dvd (h.dvd_of_dvd_mul_left g) (3^a)
    rw [←l] at u
    obtain ⟨_,u⟩ := u
    omega
  have c0 : 9*2^(16+s+29+a+1)<3^(peso (16+s+29+a) n+2) := by
    rw [w,show peso 16 n+s+6+a+2=peso 16 n+2+s+6+a by omega]
    exact sinCero hs (pesoPendiente p)
  rw [(ultimo (16+s+29+a) n).1,(ultimo (16+s+29+a) n).2,e,Nat.add_zero] at al
  obtain ⟨i,visita⟩ := retroPar f e c0 al
  rw [Nat.add_assoc (16+s) 29 a] at visita
  have := directa29 p hs sd x b div visita
  omega

#print axioms sinCero
#print axioms retroPar
#print axioms pesosCentro
#print axioms minimo29
end RamaImpar
