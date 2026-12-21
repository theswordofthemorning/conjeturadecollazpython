import FisicaPar
import Copa

/- El intervalo ya verificado basta para acotar las ventajas iniciales
   de todos los relojes, incluidos los que superan el tiempo de llegada. -/
namespace VentajaPar
open Salidas Reinicios IgualdadIdentitaria

-- Restricción del argumento de CierreFechas.ambos a los orígenes pequeños.
theorem llegada {z : ℕ} (hz : 0 < z) (h : z < 75497472) : Copa.Llega z := by
  obtain ⟨i,e⟩ := Raices.intervalo128 hz h
  have p (n : ℕ) : Copa.Llega (IgualdadIdentitaria.paso n) ↔ Copa.Llega n := by
    rcases Nat.mod_two_eq_zero_or_one n with r|r
    · rw [show IgualdadIdentitaria.paso n=T n by simp [IgualdadIdentitaria.paso,T,r]]
      exact Copa.un_paso _
    rw [paso_impar r,← Copa.un_paso (3*n+1),← Copa.un_paso n]
    rw [show T (3*n+1)=T n by simp [T,r,show (3*n+1)%2=0 by omega]]
  have q : Copa.Llega (camino i z) ↔ Copa.Llega z := by
    clear e
    induction i with
    | zero => rfl
    | succ i ih => rw [camino_mas_uno,p,ih]
  rw [e] at q
  exact q.mp ⟨0,rfl⟩

theorem alterna (i : ℕ) : 2 * peso i 1 ≤ i+1 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => decide
    | 1 => decide
    | j+2 =>
      have p := ih j (by omega)
      rw [show j+2=2+j by omega,Cota.sumaPeso,show iterar 2 1=1 by decide,
        show peso 2 1=1 by decide]
      omega

theorem visitante {z : ℕ} (hz : 0 < z) (h : z < 75497472) :
    ∃ B, ∀ n ≥ B, ∀ i, 2 * peso i z ≤ i+n := by
  obtain ⟨t,e⟩ := llegada hz h
  refine ⟨t+1,?_⟩
  intro n hn i
  by_cases hi : i ≤ t
  · have := Cota.tope i z
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t ≤ i)
  have := Cota.tope t z
  have := alterna j
  rw [Cota.sumaPeso,e]
  omega

theorem interceptos {a : ℕ} (ha : a≤75497472) :
    ∃ B, ∀ z, 0 < z → z < a → ∀ i, 2 * peso i z ≤ i+B := by
  have q : {z : ℕ | 0 < z ∧ z < a}.Finite :=
    (Set.finite_lt_nat a).subset (fun _ p => p.2)
  obtain ⟨B,d⟩ := uniforme q (fun z n => ∀ i, 2*peso i z ≤ i+n)
    (fun _ hz => visitante hz.1 (lt_of_lt_of_le hz.2 ha))
  exact ⟨B,fun z p r => d B le_rfl z ⟨p,r⟩⟩

#print axioms interceptos
end VentajaPar
