import CodexBSeries

/- Codex B · Se pueden aproximar dos escalas tan bien como se quiera.
   Una se construye con 3 y 4. La otra usa además un factor 2. -/
namespace CodexBEscalasProximas

def Escala (n : ℕ) := ∃ a b : ℕ, n=3^a*4^b
def bajo (i : ℕ) := 4^Nat.log 4 (3^i)

theorem pos (i : ℕ) : 0<bajo i := by unfold bajo;positivity
theorem piso (i : ℕ) : bajo i≤3^i := Nat.pow_log_le_self _ (by positivity)
theorem techo (i : ℕ) : 3^i<4*bajo i := by
  unfold bajo
  rw [←pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem distintos {i j : ℕ} (h : i≠j) : 3^i*bajo j≠3^j*bajo i := by
  intro g
  have div (x y : ℕ) (e : 3^x*bajo y=3^y*bajo x) : x≤y := by
    have a : 3^x∣3^y*bajo x := e ▸ dvd_mul_right _ _
    have v : Nat.Coprime (3^x) (bajo x) :=
      ((by decide : Nat.Coprime 3 4).pow_left x).pow_right _
    have l : 3^x≤3^y := Nat.le_of_dvd (by positivity) (v.dvd_of_dvd_mul_right a)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp l
  exact h (Nat.le_antisymm (div i j g) (div j i g.symm))

theorem cercanos (k : ℕ) (hk : 0<k) :
    ∃ a b, Escala a ∧ Escala b ∧ 0<b ∧ b<a ∧ k*a<(k+1)*b := by
  let f : ℕ → Fin (4*k) := fun i=>⟨(k*3^i)/bajo i,by
    rw [Nat.div_lt_iff_lt_mul (pos _)]
    exact (Nat.mul_lt_mul_of_pos_left (techo i) hk).trans_eq (by ring)⟩
  have parte (i j : ℕ) (e : f i=f j) :
      k*(3^i*bajo j)<(k+1)*(3^j*bajo i) := by
    have a := Nat.lt_mul_div_succ (k*3^i) (pos i)
    have b := Nat.mul_div_le (k*3^j) (bajo j)
    have h : (k*3^i)/bajo i=(k*3^j)/bajo j := congrArg Fin.val e
    rw [h] at a
    apply lt_of_lt_of_le (b:=(bajo i*((k*3^j)/bajo j+1))*bajo j)
    · exact (show k*(3^i*bajo j)=k*3^i*bajo j by ring).trans_lt
        (Nat.mul_lt_mul_of_pos_right a (pos j))
    have u := Nat.mul_le_mul_left (bajo i) b
    have v := Nat.mul_le_mul_left (bajo i) (piso j)
    nlinarith only [u,v]
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne (distintos h) with u|u
  · exact ⟨_,_,⟨j,_,rfl⟩,⟨i,_,rfl⟩,Nat.mul_pos (by positivity) (pos j),u,parte j i e.symm⟩
  · exact ⟨_,_,⟨i,_,rfl⟩,⟨j,_,rfl⟩,Nat.mul_pos (by positivity) (pos i),u,parte i j e⟩

theorem potencia {a : ℕ} (h : Escala a) (n : ℕ) : Escala (a^n) := by
  obtain ⟨i,j,rfl⟩ := h
  exact ⟨i*n,j*n,by rw [mul_pow,pow_mul,pow_mul]⟩

theorem aproxima (k : ℕ) (hk : 0<k) :
    ∃ a b, Escala a ∧ Escala b ∧ 0<b ∧ 2*b≤a ∧ k*a≤(k+1)*(2*b) := by
  obtain ⟨u,v,p,q,h,x,y⟩ := cercanos k hk
  have t : (0:ℝ)<v := by exact_mod_cast h
  have w : 1<(u:ℝ)/v := (one_lt_div t).mpr (by exact_mod_cast x)
  obtain ⟨n,l,r⟩ := exists_nat_pow_near (by norm_num : (1:ℝ)≤2) w
  have j : u^n≤2*v^n := by
    rw [div_pow,div_le_iff₀ (by positivity)] at l
    exact_mod_cast l
  have g : 2*v^(n+1)<u^(n+1) := by
    rw [div_pow,lt_div_iff₀ (by positivity)] at r
    exact_mod_cast r
  refine ⟨_,_,potencia p _,potencia q _,by positivity,g.le,?_⟩
  rw [pow_succ,pow_succ]
  calc
    _ = u^n*(k*u) := by ring
    _ ≤ (2*v^n)*((k+1)*v) := Nat.mul_le_mul j y.le
    _ = _ := by ring

end CodexBEscalasProximas
#print axioms CodexBEscalasProximas.aproxima
