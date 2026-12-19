import PrecioRapido

/-!
  Las hojas cuyo cociente nominal alcanza 2^(5k) cuestan a lo sumo
  una unidad. Todo recorrido se corta en un número finito de marcas.
-/
namespace Rapidez
open Finset Ratón.Flexible
variable {a b c d e i j k r s t x y z n u v N L H K : ℕ}
local notation "U" => (10000000:ℕ)
local notation "W" => (1000000:ℕ)
local notation "A" => (24082246:ℕ)
local notation "B" => (17411012:ℕ)
noncomputable section
open CollatzPosDens CollatzLocal
open scoped Classical
variable {S : Finset ℕ} {V : ℕ → Prop}

theorem salida (h : 2^(5*k)*3^r ≤ 2^s) : (2:ℝ)^(4*k)*factor3^r ≤ factor2^s := by
  have h3 := tres.1
  have h2 := dos.1
  have he : (2:ℝ)^(5*k)*3^r ≤ 2^s := by exact_mod_cast h
  apply le_of_pow_le_pow_left₀ (by decide : 5≠0) (by positivity)
  calc
    _ = (2^(4*k):ℝ)^5*(factor3^5)^r := by rw [mul_pow,←pow_mul factor3 r,←pow_mul factor3 5,Nat.mul_comm r]
    _ ≤ (2^(4*k):ℝ)^5*(3^4)^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) tres.2 _) (by positivity)
    _ = ((2:ℝ)^(5*k)*3^r)^4 := by rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
      show (4*k)*5=(5*k)*4 by ring,Nat.mul_comm 4 r]
    _ ≤ ((2:ℝ)^s)^4 := pow_le_pow_left₀ (by positivity) he _
    _ = ((2:ℝ)^4)^s := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (factor2^5)^s := pow_le_pow_left₀ (by positivity) dos.2 _
    _ = _ := by rw [←pow_mul,←pow_mul,Nat.mul_comm]

theorem hoja (hp : Pesos) (hx : ¬3 ∣ x) (hc : c≤7) (h : 2^(5*k)*3^r ≤ 2^s) :
    masa k r s x c ≤ 1 := by
  have hd := dos.1
  have hw : (valor x c:ℝ) ≤ W := by exact_mod_cast (hp _ _ hx hc).2.1
  calc
    _ ≤ tasa k r s * W := mul_le_mul_of_nonneg_left hw (tasas ..).le
    _ = (2:ℝ)^(4*k)*factor3^r/factor2^s := by rw [tasa,←div_div,div_mul_cancel₀ _ (by positivity)]
    _ ≤ 1 := (div_le_one (by positivity)).mpr (salida h)

theorem termina (h : 2*r≤s) (hu : 2^s < 2^(5*k)*3^r) : r<15*k := by
  have hp : 4^r<2^(5*k)*3^r := by
    rw [show (4:ℕ)=2^2 by decide,←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) h).trans_lt hu
  by_contra! hb
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hb
  have ht : 2^(5*k)*3^r ≤ 4^r := by
    rw [hv,show 15*k=3*(5*k) by omega,pow_add,pow_add,←mul_assoc,pow_mul 3 3,pow_mul 4 3,←mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
      (Nat.pow_le_pow_left (by decide) _)
  exact hp.not_ge ht

#print axioms salida
#print axioms hoja
#print axioms termina
end
end Rapidez
