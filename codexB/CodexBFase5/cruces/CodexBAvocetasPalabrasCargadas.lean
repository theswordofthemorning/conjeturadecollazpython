import CodexBAvocetasPesoDeUnaPalabra

/- Codex B · R701 · Avocetas. Una comparación de cuadrados acota por 2 por (31/16)^n el número de palabras que no pueden bajar mucho. -/
namespace CodexBAvocetasPalabrasCargadas
open Reinicios (peso)
open Finset
open CodexBAvocetasPesoDeUnaPalabra (valor total)
attribute [local irreducible] Reinicios.peso

def Cargada (n x : ℕ) := 2^n≤3*3^peso n x
instance (n x : ℕ) : Decidable (Cargada n x) := by unfold Cargada;infer_instance
def posibles (n : ℕ) := (range (2^n)).filter (Cargada n)

variable {n x : ℕ}

theorem cuadrado (n x : ℕ) : 3^peso n x*(15^n)^2≤(valor n x)^2 := by
  have p := CodexBAvocetasDosRazones.pocos n x
  have a : 15^n=15^peso n x*15^(n-peso n x) := by rw [←pow_add,Nat.add_sub_of_le p]
  rw [valor,a,mul_pow,←mul_assoc,mul_pow  _ (15^(n-peso n x))]
  apply Nat.mul_le_mul_right
  rw [←pow_mul,←pow_mul,Nat.mul_comm (peso n x),pow_mul,pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem minimo (b : Cargada n x) : (16*41)^n≤2*31^n*valor n x := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  calc
    _ = ((16*41)^2)^n := by rw [←pow_mul,Nat.mul_comm n 2,pow_mul]
    _ ≤ (2*(31*15)^2)^n := Nat.pow_le_pow_left (by decide) _
    _ = 2^n*((31:ℕ)^n)^2*(15^n)^2 := by rw [mul_pow,←pow_mul,Nat.mul_comm 2 n,pow_mul,mul_pow,mul_pow];ring
    _ ≤ 3*3^peso n x*(31^n)^2*(15^n)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)
    _ = 3*(31^n)^2*(3^peso n x*(15^n)^2) := by ring
    _ ≤ 2^2*(31^n)^2*(valor n x)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (cuadrado n x)
    _ = _ := by rw [mul_pow,mul_pow]

theorem pocas (n : ℕ) : 16^n*(posibles n).card≤2*31^n := by
  have b : (16*41)^n*(posibles n).card ≤ 2*31^n*41^n := by
    have u := Finset.sum_le_sum (s:=posibles n) (f:=fun _=>(16*41)^n)
      (g:=fun i=>2*31^n*valor n i) (fun i t=>minimo (mem_filter.mp t).2)
    have r : ∑ i ∈ posibles n,valor n i≤41^n := by
      have l : ∑ i ∈ range (2^n),valor n i=41^n := by simpa using total n 0 1 (by decide)
      exact (Finset.sum_le_sum_of_subset (filter_subset ..)).trans l.le
    rw [←mul_sum,sum_const,smul_eq_mul,mul_comm] at u
    exact u.trans (Nat.mul_le_mul_left _ r)
  rw [mul_pow,mul_right_comm] at b
  exact Nat.le_of_mul_le_mul_right b (by positivity)

end CodexBAvocetasPalabrasCargadas
#print axioms CodexBAvocetasPalabrasCargadas.cuadrado
#print axioms CodexBAvocetasPalabrasCargadas.minimo
#print axioms CodexBAvocetasPalabrasCargadas.pocas
