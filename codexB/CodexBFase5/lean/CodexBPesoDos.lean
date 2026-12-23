import CodexBFielCopia

/- Codex B · Las palabras de precio al menos 1/2 se cuentan sin
   redondear logaritmos. Como 362² = 3·209² + 1, una pareja
   de pesos enteros aproxima la raíz de tres desde arriba. -/
namespace CodexBPesoDos
open Salidas Reinicios Finset
variable {j x k N : ℕ}

def carga (j x : ℕ) := 362^peso j x * 209^(j-peso j x)

theorem paso (j x : ℕ) :
    carga (j+1) x=carga j x*(if iterar j x%2=1 then 362 else 209) := by
  have h := Cota.tope j x
  unfold carga
  rw [CodexBImparesDistintos.peso_uno]
  split
  · next l => rw [l,show j+1-(peso j x+1)=j-peso j x by omega,pow_succ];ring
  next l =>
    rw [show iterar j x%2=0 by omega,add_zero,show j+1-peso j x=j-peso j x+1 by omega,pow_succ]
    ring

theorem par (j x : ℕ) : carga (j+1) x+carga (j+1) (2^j+x)=carga j x*571 := by
  have h := alzar j x 1
  rw [mul_one,mul_one,add_comm x] at h
  have g : carga j (2^j+x)=carga j x := by unfold carga;rw [h.2]
  have u : 3^peso j x%2=1 := by rw [Nat.pow_mod,show 3%2=1 by decide,one_pow];decide
  rw [paso,paso,g,h.1]
  split_ifs <;> omega

theorem bloque (j : ℕ) : ∑ x∈range (2^j), carga j x=571^j := by
  induction j with
  | zero => simp [carga,peso]
  | succ j ih =>
    rw [pow_succ,mul_two,sum_range_add,←sum_add_distrib]
    simp_rw [par]
    rw [←sum_mul,ih,pow_succ]

theorem bloques (j m : ℕ) : ∑ x∈range (2^j*m), carga j x=m*571^j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.succ_mul]
    congr 1
    refine Eq.trans (sum_congr rfl ?_) (bloque j)
    intro x _
    unfold carga
    rw [add_comm,(alzar _ _ _).2]

theorem cota (j x : ℕ) : (209^2)^j * 3^peso j x≤(carga j x)^2 := by
  have w := Cota.tope j x
  unfold carga
  rw [mul_pow,pow_right_comm (362:ℕ),pow_right_comm (209:ℕ) (j-peso j x)]
  conv => lhs;rw [show (209^2:ℕ)^j=(209^2)^peso j x*(209^2)^(j-peso j x)
    by rw [←pow_add,Nat.add_sub_of_le w]]
  rw [mul_right_comm,←mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

theorem ahorra (k : ℕ) :
    (2^k*571^(20*k))^2 ≤ (8*209^2)^(20*k) := by
  rw [pow_mul,pow_mul,←mul_pow,pow_right_comm]
  exact Nat.pow_le_pow_left (by decide +kernel) _

theorem gasta (q : 2^(20*k)≤2*3^peso (20*k) x) :
    2^k*571^(20*k)≤2*2^(20*k)*carga (20*k) x := by
  apply Nat.mul_self_le_mul_self_iff.mp
  rw [←pow_two,←pow_two]
  apply le_trans (ahorra k)
  generalize 20*k=j at *
  calc
    _ = (2^j)^2 * ((209^2)^j * 2^j) := by rw [show (8:ℕ)=2^2*2 by decide,
      mul_pow,mul_pow,pow_right_comm (2:ℕ) 2];ring
    _ ≤ (2^j)^2 * ((209^2)^j * (2*3^peso j x)) := by gcongr
    _ = 2*(2^j)^2*((209^2)^j*3^peso j x) := by ring
    _ ≤ 2*(2^j)^2*(carga j x)^2 := Nat.mul_le_mul_left _ (cota j x)
    _ ≤ _ := by rw [mul_pow,mul_pow];gcongr;decide

def caras (k N : ℕ) := (range N).filter (fun x=>2^(20*k)≤2*3^peso (20*k) x)

theorem pocas (h : 2^(20*k)≤N) : #(caras k N)*2^k≤4*N := by
  let j := 20*k
  let m := N/2^j+1
  have u : N≤2^j*m := by
    have v := Nat.div_add_mod N (2^j)
    have g := Nat.mod_lt N (by positivity : 0<2^j)
    unfold m
    rw [Nat.mul_succ]
    omega
  have v : 2^j*m≤2*N := by
    unfold m
    rw [Nat.mul_succ]
    have := Nat.mul_div_le N (2^j)
    change 2^j≤N at h
    omega
  have f : (∑ x∈caras k N, carga j x)≤m*571^j := by
    rw [←bloques]
    exact sum_le_sum_of_subset ((filter_subset _ _).trans (range_mono u))
  apply Nat.le_of_mul_le_mul_right _ (show 0<571^j by positivity)
  calc
    _ = ∑ _x∈caras k N, 2^k*571^j := by rw [sum_const_nat (m:=2^k*571^j) (fun _ _=>rfl),mul_assoc]
    _ ≤ ∑ x∈caras k N, 2*2^j*carga j x := sum_le_sum (fun _ e=>gasta (mem_filter.mp e).2)
    _ ≤ 2*2^j*(m*571^j) := by rw [←mul_sum];exact Nat.mul_le_mul_left _ f
    _ = (2*(2^j*m))*571^j := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end CodexBPesoDos

#print axioms CodexBPesoDos.cota
#print axioms CodexBPesoDos.ahorra
#print axioms CodexBPesoDos.pocas
