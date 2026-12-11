import VicunasCorte
import Mathlib.Data.Nat.Prime.Basic

namespace VentanasUnaOrbita

/-- Ningún divisor impar mayor que uno puede acompañar dos pesos contiguos. -/
theorem ruptura (L s d : ℕ) (hd : Odd d)
    (h₁ : (d : ℤ) ∣ (2:ℤ)^L-3^s)
    (h₂ : (d : ℤ) ∣ (2:ℤ)^L-3^(s+1)) : d=1 := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  have h : (d : ℤ) ∣ (2:ℤ)^(L+1) := by
    refine ⟨3*a-b, ?_⟩
    rw [pow_succ] at hb ⊢
    nlinarith only [ha,hb]
  have hn : d ∣ (2:ℕ)^(L+1) := Int.natCast_dvd_natCast.mp (by simpa using h)
  exact ((Nat.coprime_two_right.mpr hd).pow_right _).eq_one_of_dvd hn

open VicunasMenores

/-- Si la diferencia inicial contiene exactamente k doses, las dos paridades
coinciden en cada reloj anterior a k y difieren en el propio reloj k. -/
theorem duracion (k x u : ℕ) :
    (∀ i<k, I i (x+2^k*(2*u+1))%2=I i x%2) ∧
    I k (x+2^k*(2*u+1))%2 ≠ I k x%2 := by
  constructor
  · intro i hi
    let e := k-i-1
    have hk : k=i+(e+1) := by dsimp [e]; omega
    have he : 2^k*(2*u+1)=2^i*(2*(2^e*(2*u+1))) := by
      rw [hk,pow_add,pow_succ]; ring
    rw [he,(traslado i x _).1]
    rw [show 3^(S i x)*(2*(2^e*(2*u+1)))=2*(3^(S i x)*(2^e*(2*u+1))) by ring]
    omega
  · rw [(traslado k x _).1]
    have ho : Odd (3^(S k x)*(2*u+1)) :=
      ((show Odd (3:ℕ) from ⟨1,rfl⟩).pow).mul ⟨u,rfl⟩
    obtain ⟨b,hb⟩ := ho
    rw [hb]
    omega

end VentanasUnaOrbita

#print axioms VentanasUnaOrbita.ruptura
#print axioms VentanasUnaOrbita.duracion
