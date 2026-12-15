/- Primer corte directo en la progresión de 29. El extremo superior
   necesita sólo s≥9. En los restos de Ratón con s≥109 también es inferior. -/
import VecinosListos
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2500000
attribute [local irreducible] iterar peso T

theorem dosListos {n h p a z : Nat} (o : z%2=1)
    (x : iterar h n+1=2^a*(3*z)) (w : peso h n+2=p+1)
    (l : Listo n h p (2^a*z-1)) (r : Listo n h (p+2) (2^a*(9*z)-1)) :
    Directa n (h+a+2) := by
  have pos : 0<z := by omega
  have y := Nat.mul_pos (Nat.two_pow_pos a) pos
  have q : 2^a*z-1+1=2^a*z := by omega
  have t : 2^a*(9*z)-1+1=2^a*(9*z) := by
    have := Nat.mul_pos (Nat.two_pow_pos a) (show 0<9*z by omega)
    omega
  have u := sigueListo l a
  have v := sigueListo r a
  have g := unos q
  have k := unos t
  have e := unos x
  rw [show 3^a*(9*z)=9*(3^a*z) by ac_rfl] at k
  rw [show 3^a*(3*z)=3*(3^a*z) by ac_rfl] at e
  rw [pesoUnos (show 2^a ∣ 2^a*z-1+1 from ⟨z,q⟩),
      show iterar a (2^a*z-1)=3^a*z-1 by omega] at u
  rw [pesoUnos (show 2^a ∣ 2^a*(9*z)-1+1 from ⟨9*z,t⟩),
      show iterar a (2^a*(9*z)-1)=9*(3^a*z)-1 by omega,
      show p+2+a=p+a+2 by omega] at v
  have f := elige (show (3^a*z)%2=1 by rw [Nat.mul_mod,imparTres,o]) u v
  apply daDirecta
  rw [sumaPesos (h+a),Salidas.sumar (h+a),sumaPesos h,Salidas.sumar h,
      pesoUnos (show 2^a ∣ iterar h n+1 from ⟨3*z,x⟩),
      show iterar a (iterar h n)=3*(3^a*z)-1 by omega,
      show peso h n+a+peso 2 (3*(3^a*z)-1)+2=p+a+1+peso 2 (3*(3^a*z)-1) by omega]
  exact f

theorem alcanza29 {n s d q t a z : Nat} (hn : 5≤n) (sd : s=9+d)
    (x : iterar 16 n+1=2^s*q) (b : 3^d*q=288248217+2^29*t)
    (r : 2567997+3^14*t=2^a*z) (o : z%2=1) :
    Directa n (16+s+29+a+2) := by
  obtain ⟨l,derecha⟩ := listos29 hn sd x b
  obtain ⟨w,y⟩ := pesosCentro sd x b (a:=0) (by simp)
  rw [show 16+s+29+0=16+s+29 by omega] at w
  rw [r] at l
  rw [show 23111973+3^16*t=2^a*(9*z) by rw [show 2^a*(9*z)=9*(2^a*z) by ac_rfl]; omega,
      show peso 16 n+2+s+7=peso 16 n+2+s+5+2 by omega] at derecha
  exact dosListos o (by rw [show 2^a*(3*z)=3*(2^a*z) by ac_rfl]; omega)
    (by omega) l derecha

theorem exacto29 {n s d q t a z : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (hn : 5≤n) (hs : 109≤s) (sd : s=9+d)
    (x : iterar 16 n+1=2^s*q) (b : 3^d*q=288248217+2^29*t)
    (r : 2567997+3^14*t=2^a*z) (o : z%2=1) (h : Nat) :
    Directa n h ↔ 16+s+29+a+2≤h := by
  constructor
  · intro v
    have u : 7703991+3^15*t=2^a*(3*z) := by
      rw [show 2^a*(3*z)=3*(2^a*z) by ac_rfl]
      omega
    have l := minimo29 p hs sd x b u (by omega)
    exact Nat.le_of_not_lt (fun e => l h e v)
  · intro v
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le v
    exact avanza (alcanza29 hn sd x b r o) k

#print axioms dosListos
#print axioms alcanza29
#print axioms exacto29
end RamaImpar
