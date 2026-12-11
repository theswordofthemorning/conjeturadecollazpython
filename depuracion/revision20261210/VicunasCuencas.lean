import VicunasFases

namespace VicunasFases

theorem tres_ciclos :
    sitio 1 1 = 1 ∧ peso 1 1 = 1 ∧
    sitio 3 5 = 5 ∧ peso 3 5 = 2 ∧
    sitio 11 17 = 17 ∧ peso 11 17 = 7 := by decide +kernel

theorem prefijos_de_altura :
    (∀ k : Fin 2, (2:ℕ)^k.val ≤ 3^(peso k.val 1)) ∧
    (∀ k : Fin 4, (2:ℕ)^k.val ≤ 3^(peso k.val 5)) ∧
    (∀ k : Fin 12, (2:ℕ)^k.val ≤ 3^(peso k.val 17)) := by decide +kernel

theorem uno_de_dos_desvios (a v m g : ℤ) (h : a-v=g) :
    2*a-2*m ≥ g ∨ 2*m-2*v ≥ g := by omega

theorem comparacion_de_la_cola : (32:ℕ)^20 > 27^20*3^3 := by decide +kernel

end VicunasFases

#print axioms VicunasFases.tres_ciclos
#print axioms VicunasFases.prefijos_de_altura
#print axioms VicunasFases.uno_de_dos_desvios
#print axioms VicunasFases.comparacion_de_la_cola
