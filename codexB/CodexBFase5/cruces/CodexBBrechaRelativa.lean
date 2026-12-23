import CodexBMenorPaso

/- Codex B · Separación relativa por un solo lado. Se verifica en
   el núcleo para todo exponente binario hasta 4096 impares.
   A partir de ahí queda explícita la consecuencia de Ellison. -/
namespace CodexBBrechaRelativa
variable {w i j : ℕ}

def escala (j : ℕ) := 2^max 2 j
def Vale (w : ℕ) := ∀ j, 0<j → j≤w → ∀ i : ℕ, 3^j<2^i →
    2^i≤escala j*(2^i-3^j)

def tramos : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_=>true
  | k+1,b,x,m=>
    let y := 3*x
    let n := if 4*m≤y then 4*m else 2*m
    decide (n≤y ∧ 2*n≤escala (b+1)*(2*n-y)) && tramos k (b+1) y n

set_option maxRecDepth 50000 in
set_option maxHeartbeats 150000000 in
theorem corta : tramos 4096 0 1 1=true := by decide +kernel

theorem par {b n : ℕ} (h : 2^n≤3^b ∧ 2*2^n≤escala b*(2*2^n-3^b))
    (g : 3^b<2^i) : 2^i≤escala b*(2^i-3^b) := by
  have l : n+1 ≤ i := by
    by_contra! v
    exact g.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : i≤n)).trans h.1)
  have u := Nat.pow_le_pow_right (by decide : 0<2) l
  rw [pow_succ'] at u
  have v := h.2
  have p : 0<escala b := by unfold escala;positivity
  have r : 3^b<2*2^n := by
    by_contra! a
    rw [Nat.sub_eq_zero_of_le a,mul_zero] at v
    have : 0<2^n := by positivity
    omega
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le u
  rw [e,show 2*2^n+k-3^b=2*2^n-3^b+k by omega,mul_add]
  exact Nat.add_le_add v (Nat.le_mul_of_pos_left _ p)

theorem correcta {k b n : ℕ} (g : tramos k b (3^b) (2^n)=true) :
    ∀ r, b<r → r≤b+k → ∀ i : ℕ, 3^r<2^i → 2^i≤escala r*(2^i-3^r) := by
  induction k generalizing b n with
  | zero => intro r p t;omega
  | succ k ih =>
    rw [tramos] at g
    let m := if 4*2^n≤3*3^b then n+2 else n+1
    have e : (if 4*2^n≤3*3^b then 4*2^n else 2*2^n)=2^m := by
      unfold m
      split <;> rw [pow_add] <;> ring
    simp only [e,Bool.and_eq_true,decide_eq_true_eq] at g
    rw [←pow_succ' 3 b] at g
    intro r p l
    by_cases s : r=b+1
    · subst r
      exact fun _=>par (n:=m) g.1
    exact ih (b:=b+1) (n:=m) g.2 r (by omega) (by omega)

theorem verificada (l : w≤4096) : Vale w :=
  fun b p s=>correcta (k:=4096) (b:=0) (n:=0) corta b p (by omega)

def Externa := ∀ i j : ℕ, 28 ≤ i → 0<j → i≤2*j → 3^j<2^i → 2^i≤2^j*(2^i-3^j)

theorem general (a : Externa) (w : ℕ) : Vale w := by
  intro j p _ i h
  by_cases l : j≤4096
  · exact verificada l j p le_rfl i h
  have t : j < i := by
    by_contra! v
    exact h.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) v).trans (Nat.pow_le_pow_left (by decide) _))
  rw [escala,max_eq_right (by omega : 2≤j)]
  rcases le_or_gt i (2*j) with g|g
  · exact a i j (by omega) p g h
  have s : 2*3^j≤2^i := by
    have u := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*j+1 ≤ i)
    rw [pow_succ',pow_mul] at u
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)).trans u
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤j by omega)
  exact (show 2^i≤2*(2^i-3^j) by omega).trans (Nat.mul_le_mul_right _ b)

end CodexBBrechaRelativa
#print axioms CodexBBrechaRelativa.corta
#print axioms CodexBBrechaRelativa.par
#print axioms CodexBBrechaRelativa.correcta
#print axioms CodexBBrechaRelativa.verificada
#print axioms CodexBBrechaRelativa.general

