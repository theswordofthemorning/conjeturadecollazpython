import CodexBFormasSimultaneas

/- Codex B · Primitiva de L*f(x)/x. En 8, 9 y 12 sólo queda un
   coeficiente común de log x y un entero. Se acota el coeficiente
   sin multiplicar denominadores de las dos aproximaciones. -/
namespace CodexBPrimitivaComun
open Real
open CodexBFormasSimultaneas
open CodexBDenominadorComun (divide)
noncomputable section
def L (D : ℕ) : ℝ := Nat.lcmUpto D
def Punto (x : ℝ) := x=8 ∨ x=9 ∨ x=12
def Entera (f : Funcion) := ∀ x, Punto x → ∃ k : ℤ, f x=k
def Primitiva (D : ℕ) (f : Funcion) :=
  ∃ (A : ℝ) (F : Funcion), 0≤A ∧ A≤L D*f (-1) ∧
    (∀ x, 0<x → HasDerivAt F (L D*f x/x) x) ∧
    ∀ x, Punto x → ∃ k : ℤ, F x=A*log x+k

variable {f g : Funcion} {D k : ℕ}
set_option maxHeartbeats 850000

theorem pos (D : ℕ) : 0<L D := by unfold L;exact_mod_cast (Nat.lcmUpto_pos D : 0<Nat.lcmUpto D)

theorem uno (D : ℕ) : Primitiva D (fun _=>1) := by
  refine ⟨L D,fun x=>L D*log x,(pos D).le,by simp,?_,fun _ _=>⟨0,by simp⟩⟩
  intro x z
  exact ((Real.hasDerivAt_log z.ne').const_mul _).congr_deriv (by rw [mul_one,div_eq_mul_inv])

theorem potencia (r : k+1≤D) (e : Entera f) (s : ℝ) (S : s^2=1)
    (p : 0≤f (-1)) (h : ∀ x, 0<x → HasDerivAt f (s*f x/x) x)
    (c : ∃ n : ℤ, s=n) : Primitiva D (fun x=>f x^(k+1)) := by
  obtain ⟨b,t⟩ := divide (by omega) r
  have q : L D = ((k:ℝ)+1)*b := by unfold L;rw [t];push_cast;rfl
  refine ⟨0,fun x=>s*b*f x^(k+1),le_rfl,mul_nonneg (pos D).le (pow_nonneg p _),?_,?_⟩
  · intro x z
    refine (((h x z).pow (k+1)).const_mul (s*b)).congr_deriv ?_
    rw [Nat.add_sub_cancel,q,Nat.cast_add,Nat.cast_one]
    calc
      _ = s^2*(((k:ℝ)+1)*b*f x^(k+1)/x) := by ring
      _ = _ := by rw [S,one_mul]
  intro x hx
  obtain ⟨u,v⟩ := e x hx
  obtain ⟨a,h⟩ := c
  exact ⟨a*b*u^(k+1),by dsimp only;rw [v,h];push_cast;ring⟩

theorem izquierda (h : k≤D) : Primitiva D (a k) := by
  cases k with
  | zero => simpa [a,show a 0=(fun _=>1) from by funext;rw [a,pow_zero]] using uno D
  | succ k =>
    refine potencia (f:=fun x=>-x) h ?_ 1 (by norm_num) (by norm_num) ?_ ⟨1,by norm_num⟩
    · rintro _ (rfl|rfl|rfl)
      · exact ⟨-8,by norm_num⟩
      · exact ⟨-9,by norm_num⟩
      exact ⟨-12,by norm_num⟩
    intro x z
    exact (hasDerivAt_id' x).neg.congr_deriv (by field_simp)

theorem derecha (h : k≤D) : Primitiva D (b k) := by
  cases k with
  | zero => rw [show b 0=(fun _=>1) from by funext;rw [b,pow_zero]];exact uno D
  | succ k =>
    refine potencia (f:=fun x=>-72/x) h ?_ (-1) (by norm_num) (by norm_num) ?_ ⟨-1,by norm_num⟩
    · rintro _ (rfl|rfl|rfl)
      · exact ⟨-9,by norm_num⟩
      · exact ⟨-8,by norm_num⟩
      exact ⟨-6,by norm_num⟩
    intro x z
    exact ((hasDerivAt_const x (-72:ℝ)).div (hasDerivAt_id' x) z.ne').congr_deriv
      (by field_simp;ring)

theorem integra (h : Forma D f) : Primitiva D f := by
  induction h with
  | izq h => exact izquierda h
  | der h => exact derecha h
  | mas _ _ u v =>
    obtain ⟨A,F,l,t,d,r⟩ := u
    obtain ⟨B,G,p,y,e,w⟩ := v
    refine ⟨A+B,fun x=>F x+G x,add_nonneg l p,by rw [mul_add];exact add_le_add t y,
      fun x z=>((d x z).add (e x z)).congr_deriv (by ring),?_⟩
    intro x hx
    obtain ⟨m,a⟩ := r x hx
    obtain ⟨n,b⟩ := w x hx
    exact ⟨m+n,by dsimp only;rw [a,b,Int.cast_add];ring⟩
  | vez n _ u =>
    obtain ⟨A,F,l,t,d,r⟩ := u
    refine ⟨n*A,fun x=>n*F x,mul_nonneg (Nat.cast_nonneg _) l,
      by rw [mul_left_comm (L D)];exact mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _),
      fun x z=>((d x z).const_mul (n:ℝ)).congr_deriv (by ring),?_⟩
    intro x hx
    obtain ⟨m,a⟩ := r x hx
    exact ⟨n*m,by dsimp only;rw [a];push_cast;ring⟩
  | igual _ w u =>
    obtain ⟨A,F,l,t,d,r⟩ := u
    exact ⟨A,F,l,by rwa [←w _ (by norm_num : (-1:ℝ)≠0)],
      fun x z=>by rw [←w _ z.ne'];exact d x z,r⟩

end
end CodexBPrimitivaComun
#print axioms CodexBPrimitivaComun.potencia
#print axioms CodexBPrimitivaComun.integra
