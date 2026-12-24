import CodexBAvocetasElPesoDeLosPares

/- Codex B · R862 · Avocetas. El verificador filtrado mira a lo sumo (a+m) por (44/25)^d inicios. La fracción examinada cae al menos geométricamente, cualquiera que sea R. -/
namespace CodexBAvocetasColasQueOcupanPocoTablero
open Salidas (T iterar)
open Reinicios (peso)
open Finset
open CodexBAvocetasPesoDeUnaPalabra (reparte avanza)
open CodexBAvocetasSoloLosTramosQueConfluyen (mira Filtro)
attribute [local irreducible] Salidas.T Reinicios.peso Salidas.iterar
variable {a m d L R i x : ℕ}

open CodexBAvocetasElPesoDeLosPares (pares dentro vuelta)

theorem coste (l : 4*peso d x≤d) : 25^d≤11^d*pares d x := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  calc
    _ = (25^4)^d := by rw [←pow_mul,mul_comm d 4,pow_mul]
    _ ≤ (11^4*3^3)^d := Nat.pow_le_pow_left (by decide) _
    _ = (11^d)^4*3^(3*d) := by rw [mul_pow,←pow_mul,mul_comm 4 d,pow_mul,pow_mul]
    _ ≤ (11^d)^4*3^((d-peso d x)*4) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [pow_mul,pares,mul_pow]

theorem mide (a m L R d : ℕ) :
    25^d*(mira a m L R d).card ≤ 11^d*∑ i ∈ range (2^d),pares d (a+m*i) := by
  have f (i : ℕ) (u : i∈mira a m L R d) : 25^d≤11^d*pares d (a+m*i) :=
    coste (mem_filter.mp u).2.2.2.1
  have h := Finset.sum_le_sum f
  rw [sum_const,smul_eq_mul,mul_comm,←mul_sum] at h
  exact h.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset ..)))

theorem fraccion (p : 0<m) (a L R d : ℕ) :
    25^d*(mira a m L R d).card ≤ (a+m)*22^d*2^d := by
  apply (mide ..).trans
  apply (Nat.mul_le_mul_left _ (dentro p a d)).trans
  rw [mul_left_comm,mul_assoc,←mul_pow,←mul_pow]
  exact le_rfl

theorem impar (p : Odd m) (a L R d : ℕ) :
    25^d*(mira a m L R d).card ≤ 44^d := by
  have t := mide a m L R d
  rwa [vuelta _ _ _ p,←mul_pow] at t

end CodexBAvocetasColasQueOcupanPocoTablero
#print axioms CodexBAvocetasColasQueOcupanPocoTablero.coste
#print axioms CodexBAvocetasColasQueOcupanPocoTablero.mide
#print axioms CodexBAvocetasColasQueOcupanPocoTablero.fraccion
#print axioms CodexBAvocetasColasQueOcupanPocoTablero.impar
