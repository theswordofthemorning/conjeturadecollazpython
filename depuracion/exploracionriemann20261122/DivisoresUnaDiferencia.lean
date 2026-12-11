import VentanasUnaOrbita

namespace DivisoresUnaDiferencia

/-- El pasado da el factor ternario a partir de la igualdad afín de diferencias. -/
theorem pasado {a s D E : ℕ} (h : 2^a * D = 3^s * E) : 3^s ∣ D := by
  have cop : Nat.Coprime (3^s) (2^a) :=
    ((by decide : Nat.Coprime 3 2).pow_left s).pow_right a
  exact cop.dvd_of_dvd_mul_left (h ▸ dvd_mul_right (3^s) E)

/-- Los dos soportes primos y el factor coprimo de la ventana se acumulan
en la diferencia del mismo par de puntos. -/
theorem factores {K s d D : ℕ} (h₂ : 2^K ∣ D) (h₃ : 3^s ∣ D)
    (hd : d ∣ D) (c₂ : Nat.Coprime 2 d) (c₃ : Nat.Coprime 3 d) :
    2^K * 3^s * d ∣ D := by
  have c : Nat.Coprime (2^K) (3^s) :=
    ((by decide : Nat.Coprime 2 3).pow_left K).pow_right s
  exact ((c₂.pow_left K).mul_left (c₃.pow_left s)).mul_dvd_of_dvd_of_dvd
    (c.mul_dvd_of_dvd_of_dvd h₂ h₃) hd

end DivisoresUnaDiferencia

#print axioms DivisoresUnaDiferencia.pasado
#print axioms DivisoresUnaDiferencia.factores
