import CodexBContraccion

/- Codex B · Una lista que reproduce otra un poco más corta en cada
   bloque sólo puede cambiar con coste finito. -/
namespace CodexBPliegue
open Filter Auditoria CodexBContraccion
noncomputable section
variable {f g : ℕ → ℝ} {q : ℕ → ℕ}

def Par (f : ℕ → ℝ) : Prop := ∀ n, f (2*n)=f n
def Cambios (f : ℕ → ℝ) : Prop := Casi f (fun n=>f (n+1))
def Arbol (f : ℕ → ℝ) : Prop := Casi f (fun n=>f (n/2))

theorem antes (h : Casi (fun n=>f (n+1)) (fun n=>g (n+1))) : Casi f g := by
  unfold Casi at *
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _=>by positivity)
    (fun i=>div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by push_cast;linarith)) h

theorem desplaza (h : Casi f g) : Casi (fun n=>f (n+1)) (fun n=>g (n+1)) := by
  simpa only [one_mul] using h.restricta (by decide : 0<1) 1

theorem dobles (p : Par f) (t : Par g)
    (s : Casi (fun n=>f (2*n+1)) (fun n=>g (2*n+1))) : Casi f g := by
  let b := fun n=>if n%2=0 then g n else f n
  have h : Casi g b := by
    apply Casi.reunir (m:=2) (by decide)
    intro r l
    have : r=0 ∨ r=1 := by omega
    rcases this with rfl|rfl
    · exact Casi.exacta fun i=>by rw [show b (2*i+0)=g (2*i+0) by simp [b]]
    · have ob (i:ℕ) : b (2*i+1)=f (2*i+1) := ite_eq_right (by omega)
      simp only [ob]
      exact s.simetria
  refine copia (K:=3) (q:=fun n=>n/2) (P:=fun n=>n%2=0)
    (Casi.exacta (f:=f) (fun _=>rfl)) h ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n l
    omega
  · intro x a y d e
    change x%2=0 at a
    change y%2=0 at d
    dsimp at e
    omega
  · intro n l
    simp only [b,ite_eq_left l]
    exact ⟨by simpa only [show 2*(n/2)=n by omega] using p (n/2),
      by simpa only [show 2*(n/2)=n by omega] using t (n/2)⟩
  · intro n l
    simp [b,l]

theorem pliega (s : Casi f (fun n=>f (q n)))
    (p : ∀ n, q (n+1)=q n ∨ q (n+1)=q n+1)
    (r : ∀ᶠ n in atTop, (7+1)*(q n+1) ≤ 7*(n+1)) : Cambios f := by
  have m : Monotone q := monotone_nat_of_le_succ (fun i=>by have := p i;omega)
  refine copia (K:=7) (P:=fun n=>q (n+1)=q n+1) (q:=q) s (desplaza s) ?_ ?_ ?_ ?_
  · filter_upwards [r] with n l using fun _=>l
  · intro x h y g e
    change q (x+1)=q x+1 at h
    change q (y+1)=q y+1 at g
    rcases lt_trichotomy x y with a|a|a
    · have : q (x+1)≤q y := m (Nat.succ_le_of_lt a)
      omega
    · exact a
    · have : q (y+1)≤q x := m (Nat.succ_le_of_lt a)
      omega
  · intro n l
    exact ⟨rfl,by rw [l]⟩
  · intro n l
    rw [(p n).resolve_right l]

theorem binario (p : Par f) (s : Cambios f) : Arbol f := by
  apply Casi.reunir (m:=2) (by decide)
  intro r l
  have u : r=0 ∨ r=1 := by omega
  rcases u with rfl|rfl
  · exact Casi.exacta (fun n=>by rw [show (2*n+0)/2=n by omega,add_zero,p])
  · have e := Casi.restricta s (by decide : 0<2) 0
    unfold Par at p
    simpa only [add_zero,p,show ∀ n:ℕ, (2*n+1)/2=n by intro n;omega] using e.simetria

end
end CodexBPliegue
#print axioms CodexBPliegue.dobles
#print axioms CodexBPliegue.pliega
#print axioms CodexBPliegue.binario
