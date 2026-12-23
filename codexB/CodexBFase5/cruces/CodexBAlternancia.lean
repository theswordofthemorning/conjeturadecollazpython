import CodexBPromedioSigno
import CodexBEscalasProximas

/- Codex B · Si los cambios de signo tuvieran coste armónico finito,
   duplicar invertiría la media y triplicar la conservaría. La proximidad
   entre 2·3^i·4^j y 3^k·4^l obligaría a que la media tendiese a cero. -/
namespace CodexBAlternancia
open Auditoria CodexBPliegue CodexBFronteraProgresion CodexBEscalasProximas
open CodexBPromedioSigno Filter Topology Finset
noncomputable section
variable {f g : ℕ → ℝ} {a b : ℕ}

def Alterna (f : ℕ → ℝ) :=
  (∀ n, f (2*n)= -f n) ∧ (∀ n, f (3*n+2)= -f (2*n+1))

theorem menos (h : Casi f g) : Casi (fun n=> -f n) (fun n=> -g n) := by
  unfold Casi at *
  exact h.congr fun n=>by rw [neg_sub_neg,abs_sub_comm]

def Conserva (f : ℕ → ℝ) (a : ℕ) := Casi (fun n=>f (a*n)) f

theorem comp (u : Conserva f a) (v : Conserva f b) (p : 0<b) :
    Conserva f (a*b) := by
  have s := Casi.restricta u p 0
  simp only [add_zero,←Nat.mul_assoc] at s
  exact s.cadena v

theorem pot (u : Conserva f a) (p : 0<a) (k : ℕ) :
    Conserva f (a^k) := by
  induction k with
  | zero => exact Casi.exacta (fun i=>by simp)
  | succ k ih => rw [pow_succ];exact comp ih u p

theorem tres (h : Alterna f) (c : Cambios f) : Conserva f 3 := by
  have u := corre c (by decide : 0<3) 0 2
  have v := menos (corre c (by decide : 0<2) 1 0)
  simp only [add_zero,h.2] at u
  simp only [add_zero,h.1,neg_neg] at v
  exact u.cadena v

theorem conserva (h : Alterna f) (c : Cambios f) (s : Escala a) :
    Conserva f a := by
  obtain ⟨i,j,rfl⟩ := s
  have p : Conserva f 4 := Casi.exacta fun n=>by
    rw [show 4*n=2*(2*n) by omega,h.1,h.1,neg_neg]
  exact comp (pot (tres h c) (by decide) i) (pot p (by decide) j) (by positivity)

theorem invierte (h : Alterna f) (c : Cambios f) (s : Escala b) (l : 0<b) :
    Tendsto (fun n=>media f (2*b*n)+media f n) atTop (𝓝 0) := by
  have p : Casi (fun n=>f (2*b*n)) (fun n=> -f n) := by
    simp only [Nat.mul_assoc,h.1]
    exact menos (conserva h c s)
  have q := junta (by omega : 0<2*b) c p
  simpa only [media,Arbol.acum,sum_neg_distrib,neg_div,sub_neg_eq_add] using q

theorem estrecha (u : ∀ n, |f n|≤1) {k : ℕ} (p : 0<k)
    (l : 0<b) (e : b≤a) (q : k*a≤(k+1)*b) (n : ℕ) (v : 0<n) :
    |media f (a*n)-media f (b*n)|≤2/(k:ℝ) := by
  apply (diferencia u (Nat.mul_pos l v) (Nat.mul_le_mul_right n e)).trans
  have t : (k:ℝ)*(a*n:ℕ)≤(k+1:ℝ)*(b*n:ℕ) := by
    exact_mod_cast (show k*(a*n)≤(k+1)*(b*n) by
      rw [←Nat.mul_assoc,←Nat.mul_assoc];exact Nat.mul_le_mul_right n q)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem cero (h : Alterna f) (u : ∀ n, |f n|≤1) (c : Cambios f) :
    Tendsto (media f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨k,v⟩ := exists_nat_gt (4/ε)
  have l : 0<(k:ℝ) := lt_trans (by positivity) v
  have l' : 0<k := by exact_mod_cast l
  obtain ⟨a,b,s,t,w,e,q⟩ := aproxima k l'
  have m := junta (by omega : 0<a) c (conserva h c s)
  have r := invierte h c t w
  have j : 2/(k:ℝ)<ε/2 := by
    rw [div_lt_iff₀ l]
    linarith only [(div_lt_iff₀ p).mp v]
  have z : 0<ε/2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp m _ z,Metric.tendsto_nhds.mp r _ z,
    eventually_ge_atTop 1] with n x y hn
  rw [Real.dist_eq,sub_zero] at x y ⊢
  have d := (estrecha u l' (by omega) e q n hn).trans_lt j
  have u1 := abs_lt.mp x
  have u2 := abs_lt.mp y
  have u3 := abs_lt.mp d
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end
end CodexBAlternancia
#print axioms CodexBAlternancia.conserva
#print axioms CodexBAlternancia.invierte
#print axioms CodexBAlternancia.cero
