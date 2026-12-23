import CodexBRepartoDirecto

/- Codex B · Descuento de pesos atípicos y excesos grandes. -/
namespace CodexBBandaPeso
open CodexBRepartoDirecto CodexBRelojMitad CodexBMargenes Finset Salidas Reinicios
variable {d n x y a b q : ℕ}

def D (n : ℕ) := 22400*n
def pesoAlto (n : ℕ) := (range (2^D n)).filter (fun x=>11216*n<peso (D n) x)
def pesoBajo (n : ℕ) := (range (2^D n)).filter (fun x=>peso (D n) x<11184*n)
def fuera (n : ℕ) := (range (2^D n)).filter (fun x=>2^(D n)*2^n<exceso (D n) x)

theorem markov (s : Finset ℕ) (g : ℕ → ℕ) (h : s ⊆ range q) (l : ∀ i∈s, b≤g i) :
    #s*b≤∑ i ∈ range q, g i := by
  calc
    _ = ∑ _i ∈ s, b := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ i ∈ s, g i := sum_le_sum l
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>Nat.zero_le _)

theorem sustituye (l : a≤x) (h : a+b=x+y) :
    351^a*350^b ≤ 351^x*350^y := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show b=z+y by omega,pow_add,pow_add,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) z))

theorem borde (n q : ℕ) (p : q*(351^(11216*n)*350^(11184*n)) ≤ 701^D n) :
    64^n*q ≤ 2^D n*63^n := by
  have t := Nat.pow_le_pow_left peso_entero n
  rw [mul_pow,mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul] at t
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<351^(11216*n)*350^(11184*n))
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left (64^n) p).trans t

theorem altos (n : ℕ) : 64^n*#(pesoAlto n) ≤ 2^D n*63^n := by
  apply borde
  rw [show 701=351+350 by decide,←binomio]
  apply markov _ _ (filter_subset _ _)
  intro i v
  have t := (mem_filter.mp v).2
  have e := CodexBTrazo.cota (D n) i
  unfold marca
  exact sustituye t.le (by unfold D at *;omega)

theorem bajos (n : ℕ) : 64^n*#(pesoBajo n) ≤ 2^D n*63^n := by
  apply borde
  rw [show 701=350+351 by decide,←binomio]
  apply markov _ _ (filter_subset _ _)
  intro i v
  have t := (mem_filter.mp v).2
  have e := CodexBTrazo.cota (D n) i
  unfold marca
  rw [mul_comm (350^_)]
  apply sustituye <;> unfold D at * <;> omega

theorem excesos (n : ℕ) : 2^n*#(fuera n) ≤ D n*2^D n := by
  have s : #(fuera n)*(2^(D n)*2^n) ≤ ∑ i ∈ range (2^D n), exceso (D n) i :=
    markov _ _ (filter_subset _ _) (fun i v=>(mem_filter.mp v).2.le)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^D n)
  calc
    _ = #(fuera n)*(2^(D n)*2^n) := by ring
    _ ≤ 4*(∑ i ∈ range (2^D n), exceso (D n) i) :=
      s.trans (Nat.le_mul_of_pos_left _ (by decide))
    _ = _ := by rw [exacto,mul_assoc]

theorem sano (l : x<2^D n) (u : x∉pesoAlto n) (v : x∉pesoBajo n)
    (w : x∉fuera n) :
    Bueno n (peso (D n) x) ∧ exceso (D n) x ≤ 2^(D n)*2^n := by
  simp only [pesoAlto,pesoBajo,fuera,mem_filter,mem_range,l,true_and,not_lt] at u v w
  exact ⟨⟨v,u⟩,w⟩

end CodexBBandaPeso
#print axioms CodexBBandaPeso.altos
#print axioms CodexBBandaPeso.bajos
#print axioms CodexBBandaPeso.excesos
