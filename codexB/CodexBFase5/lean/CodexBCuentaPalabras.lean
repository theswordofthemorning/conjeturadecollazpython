import CodexBProgresionesL

/- Codex B · Recuento entero para las entradas que permanecen altas.
   Pesos 7 y 4. Se conservan los bloques completos de paridad. -/
namespace CodexBCuentaPalabras
open Salidas Reinicios Cota Finset
variable {x i j u v r s a : ℕ}

def valor (j x : ℕ) := 7^(peso j x)*4^(j-peso j x)

theorem suma (j x : ℕ) :
    valor (j+1) x=valor j x * (if iterar j x%2=1 then 7 else 4) := by
  have h := tope j x
  unfold valor
  rw [sumaPeso]
  have l : peso 1 (iterar j x)=iterar j x%2 := by simp [peso]
  rw [l]
  split
  · rename_i g
    rw [g,show j+1-(peso j x+1)=j-peso j x by omega,pow_succ]
    ring
  rename_i g
  rw [show iterar j x%2=0 by omega,add_zero,show j+1-peso j x=j-peso j x+1 by omega,
    pow_succ]
  ring

theorem pareja (j x : ℕ) :
    valor (j+1) x+valor (j+1) (2^j+x)=valor j x*11 := by
  have h := alzar j x 1
  rw [mul_one,mul_one,add_comm x] at h
  have g : valor j (2^j+x)=valor j x := by unfold valor;rw [h.2]
  have u : (3^peso j x)%2=1 := by
    rw [Nat.pow_mod,show 3%2=1 by decide,one_pow];decide
  rw [suma,suma,g,h.1]
  split_ifs <;> omega

theorem bloque (j : ℕ) : ∑ x ∈ range (2^j), valor j x=11^j := by
  induction j with
  | zero => simp [valor,peso]
  | succ j ih =>
    rw [pow_succ, mul_two, sum_range_add,←sum_add_distrib]
    simp_rw [pareja]
    rw [←sum_mul,ih,pow_succ]

theorem bloques (j m : ℕ) : ∑ x ∈ range (2^j*m), valor j x=m*11^j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.succ_mul]
    congr 1
    refine Eq.trans (sum_congr rfl ?_) (bloque j)
    intro x _
    unfold valor
    rw [add_comm,(alzar _ _ _).2]

theorem completa (p : j≤a) : (∑ x ∈ range (2^a), valor j x)*2^j=2^a*11^j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [pow_add,bloques]
  ring

theorem valor_alto (x j : ℕ) : 16^j*3^peso j x ≤ valor j x ^ 2 := by
  have h := tope j x
  unfold valor
  calc
    _ = 48^peso j x*16^(j-peso j x) := by
      rw [show (48:ℕ)=16*3 by decide,mul_pow]
      conv => lhs;rw [show 16^j=16^peso j x*16^(j-peso j x) by
        rw [←pow_add,Nat.add_sub_of_le h]]
      ring
    _ ≤ 49^peso j x*16^(j-peso j x) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [show (49:ℕ)=7^2 by decide,show (16:ℕ)=4^2 by decide,
      pow_right_comm,pow_right_comm (4:ℕ),mul_pow]

end CodexBCuentaPalabras

#print axioms CodexBCuentaPalabras.pareja
#print axioms CodexBCuentaPalabras.bloque
#print axioms CodexBCuentaPalabras.completa
#print axioms CodexBCuentaPalabras.valor_alto
