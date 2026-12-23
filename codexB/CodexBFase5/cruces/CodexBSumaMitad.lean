import CodexBCasillasMitad

/- Codex B · Una sola lista de exclusión de coste armónico finito.
   No hay que cambiarla al elegir más padres, filas o relojes. -/
namespace CodexBSumaMitad
open Filter Finset CodexBCasillasMitad CodexBBandaPeso
noncomputable section
variable {h j x : ℕ}

def razon : ℝ := 2*(63/64:ℝ)^45

theorem pequena : razon<1 := by norm_num [razon]

theorem longitud (v : 28≤j) : D (45*j)≤2^j := by
  induction j,v using Nat.le_induction with
  | base => decide
  | succ j t ih => rw [pow_succ];unfold D at *;omega

theorem logaritmo (v : x∈tramo h) : Nat.log 2 x=h :=
  Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp v).1 (mem_Ico.mp v).2

theorem agrupa_dos (v : 28≤j) :
    agrupa (agrupa carga) j ≤ 224012*razon^j := by
  unfold agrupa
  calc
    _ ≤ #(tramo j) • (224012*(63/64:ℝ)^(45*j)) := by
      apply sum_le_card_nsmul
      intro h e
      exact dias ((longitud v).trans (mem_Ico.mp e).1) (fun x p=>by
        rw [nivel,logaritmo p,logaritmo e])
    _ = _ := by
      have z : #(tramo j)=2^j := by rw [tramo,Nat.card_Ico,pow_succ];omega
      rw [z,nsmul_eq_mul,razon,mul_pow,pow_mul]
      push_cast
      ring

theorem finita : Summable carga := by
  apply por_tramos positivo
  apply por_tramos (pos positivo)
  rw [←summable_nat_add_iff 28]
  have s := (summable_geometric_of_lt_one (by unfold razon;positivity) pequena).mul_left
    (224012:ℝ)
  apply Summable.of_nonneg_of_le (fun i=>pos (pos positivo) (i+28)) _
    ((summable_nat_add_iff 28).mpr s)
  intro n
  exact agrupa_dos (by omega)

theorem nivel_alto (b : ℕ) (h : 2^(2^b)≤x) : b≤nivel x := by
  have v := Nat.le_log_of_pow_le (by decide : 1<2) h
  have w := Nat.le_log_of_pow_le (by decide : 1<2) v
  unfold nivel;omega

def ancho (x : ℕ) := Nat.log 2 x ^ 1008000

theorem log_cota (p : 2≤x) : 2^D (nivel x) ≤ ancho x := by
  have l : 1≤Nat.log 2 x := Nat.le_log_of_pow_le (by decide) (by simpa using p)
  rw [show D (nivel x)=Nat.log 2 (Nat.log 2 x)*1008000 by unfold D nivel;omega,pow_mul]
  unfold ancho
  generalize (1008000:ℕ) = k
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : Nat.log 2 x≠0)) k

end
end CodexBSumaMitad
#print axioms CodexBSumaMitad.finita
#print axioms CodexBSumaMitad.log_cota
