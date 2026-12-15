/- Regla sin hipótesis de comparación entre alturas. En C₂ el reloj
   directo se decide por completo al mirar la diferencia. -/
import CorteDiferencia
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2900000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem parFinal {n s q x h a z : Nat}
    (p : n%589824 ∈ QuinceMenos.pendientes)
    (e : iterar 16 n+1=2^s*q) (c : x+1=3^s*q)
    (hs : 4*(h-peso h x)+21≤s) (r : iterar h x+1=2^a*(3*z)) (o : z%2=1)
    (g : Directa n (16+s+h+a+1)) : Directa n (16+s+h+a) := by
  obtain ⟨k,kl,kh,ad,y⟩ := antesPar p e c hs r o g
  have w : peso (h+a) x=peso h x+a := by
    rw [sumaPesos,pesoUnos (show 2^a ∣ iterar h x+1 from ⟨3*z,r⟩)]
  have hq : 0<q := by
    cases q with
    | zero => rw [Nat.mul_zero] at c; omega
    | succ => omega
  have u := Nat.mul_pos (Nat.pow_pos (n:=s-k) (by decide : 0<3)) hq
  have f := mismoPeso c (by omega : 3^(s-k)*q-1+1=3^(s-k)*q)
    (by omega : h+a-peso (h+a) x<s) y
  have v := cantidad (h+a) (3^(s-k)*q-1)
  rw [Nat.add_assoc (16+s)]
  exact (nivelesRatón p e c (by omega : 4*(h+a-peso (h+a) x)+17≤s)).mpr
    ⟨k,kl,by omega,ad,y⟩

theorem fechaCopa {n s q x h a z : Nat}
    (p : n%589824 ∈ QuinceMenos.pendientes)
    (e : iterar 16 n+1=2^s*q) (c : x+1=3^s*q)
    (hs : 4*(h-peso h x)+21≤s) (r : iterar h x+1=2^a*(3*z)) (o : z%2=1)
    (l : Listo n (16+s+h) (peso (16+s+h) n+1) (2^a*z-1))
    (b : Listo n (16+s+h) (peso (16+s+h) n+3) (2^a*(9*z)-1))
    (i : Nat) : Directa n (16+s+h+i) ↔
      a+2≤i ∨ FuncionaD n s q x h (min i a) := by
  have f := unos e
  rw [←Salidas.sumar] at f
  have t : iterar (16+s+h) n+1=2^a*(3*z) := by
    rw [Salidas.sumar,show iterar (16+s) n=x by omega,r]
  have u := dosListos o t rfl l b
  have d := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right i a))
    (show 2^a ∣ iterar h x+1 from ⟨3*z,r⟩)
  rw [←corteD p e c (by omega) d]
  constructor
  · intro g
    by_cases a1 : i≤a
    · rw [Nat.min_eq_left a1]
      exact Or.inr g
    rw [Nat.min_eq_right (by omega : a≤i)]
    by_cases a2 : i=a+1
    · rw [a2,←Nat.add_assoc] at g
      exact Or.inr (parFinal p e c hs r o g)
    · exact Or.inl (by omega)
  · rintro (v|v)
    · have z1 := avanza u (i-(a+2))
      rwa [show 16+s+h+a+2+(i-(a+2))=16+s+h+i by omega] at z1
    · have z1 := avanza v (i-min i a)
      rwa [show 16+s+h+min i a+(i-min i a)=16+s+h+i by omega] at z1

#print axioms parFinal
#print axioms fechaCopa
end RamaImpar
