import CostoPar

/- El adelanto de los impares exige además cierto número de pasos.
   Se expresa el logaritmo en base dos por una desigualdad de enteros. -/
namespace RelojPar
open Salidas
variable {n v j B y a x D k : ℕ}
set_option exponentiation.threshold 1800

theorem plazo (ha : 0 < a) (hw : 11 ≤ Reinicios.peso 16 a) (p : reserva a)
    (e : x=origen a B v) (r : 2^n ∣ iterar 16 x + 1)
    (b : 2^k < 2^16*3^B) (m : y < x) (q : iterar D y = iterar (16+n) x) :
    k+n+1 < D := by
  obtain ⟨L,h,t⟩ := caro ha hw p e r m q
  have g : k < L := by
    by_contra! l
    exact b.not_ge (h.trans (Nat.pow_le_pow_right (by decide) l))
  omega

theorem anticipado (ha : 0 < a) (hw : 11 ≤ Reinicios.peso 16 a) (p : reserva a)
    (e : x=origen a B v) (r : 2^n ∣ iterar 16 x + 1)
    (b : 2^k < 2^16*3^B) (m : y < x) (l : j ≤ 16+n) (q : iterar D y = iterar j x) :
    k+j+1 < D+16 := by
  obtain ⟨f,u⟩ := Nat.exists_eq_add_of_le l
  have g : iterar (D+f) y = iterar (16+n) x := by rw [u,sumar,sumar,q]
  have := plazo ha hw p e r b m g
  omega

theorem familia_larga (ha : 0 < a) (hw : 11 ≤ Reinicios.peso 16 a) (p : reserva a)
    (k n B : ℕ) (b : 2^k < 2^16*3^B) :
    ∃ t < 2^n, ∀ q, ∀ y < origen a B (t+2^n*q), ∀ j ≤ 16+n, ∀ D,
      iterar D y = iterar j (origen a B (t+2^n*q)) → k+j+1 < D+16 := by
  obtain ⟨t,h,u⟩ := clases a n B
  exact ⟨t,h,fun q _ m _ l _ z => anticipado ha hw p rfl (u q) b m l z⟩

theorem ejemplo_largo :
    ∃ t < 2^373, ∀ q, ∀ y < origen 65535 373 (t+2^373*q), ∀ j ≤ 389, ∀ D ≤ j+592,
      iterar D y ≠ iterar j (origen 65535 373 (t+2^373*q)) := by
  obtain ⟨t,h,p⟩ := familia_larga (by decide) (by decide +kernel) caso 607 373 373
    (by decide +kernel)
  refine ⟨t,h,?_⟩
  intro q y m j l D b e
  have := p q y m j l D e
  omega

#print axioms plazo
#print axioms anticipado
#print axioms familia_larga
#print axioms ejemplo_largo
end RelojPar
