import CodexBGaoPotencias
import CodexBCitaEnBloque

/- Codex B · Densidad de las reuniones uniformes en las casillas
   de profundidad D para cualquier par de rectas reducidas. -/
namespace CodexBGaoRectas
open Salidas Reinicios Finset Filter Topology Hienas
open CodexBGaoPorTres CodexBGaoPotencias CodexBHuecosBinomiales
open CodexBPendientesImpares CodexBCitaEnBloque
noncomputable section
attribute [local irreducible] T iterar peso E
variable {x y a b c n D k : ℕ}

def fraccion (x a y b D : ℕ) := (#(bien D x a y b) : ℝ)/2^D
def Mismo (a b : ℕ) := ∃ p q : ℕ, 3^p*a=3^q*b

theorem gao : Tendsto (fun D:ℕ=> (F D:ℝ)/2^D) atTop (𝓝 0) := by
  have h : Tendsto dbarra atTop (𝓝 1) := GaoLiteral.conjetura_gao_literal.1
  have t := h.const_sub 1
  rw [sub_self] at t
  exact t.congr (fun D=>CodexBDensidadBloques.diferencia D)

theorem gao_siguiente : Tendsto (fun D:ℕ=> (F (D+1):ℝ)/2^D) atTop (𝓝 0) := by
  have s : Tendsto (fun D:ℕ=>D+1) atTop atTop :=
    tendsto_atTop_mono (fun _=>Nat.le_add_right _ _) tendsto_id
  have t := (gao.comp s).mul_const 2
  rw [zero_mul] at t
  refine t.congr ?_
  intro D
  simp only [Function.comp_apply,pow_succ]
  field_simp

theorem base (p : Odd k) (x h y j : ℕ) :
    Tendsto (fraccion x (3^h*k) y (3^j*k)) atTop (𝓝 1) := by
  let a := 3^h*k
  let b := 3^j*k
  have u := (gao.const_mul (↑(x+y+2*(h+j)):ℝ)).add (gao_siguiente.const_mul (↑(h+j):ℝ))
  rw [mul_zero,mul_zero,add_zero] at u
  have v : Tendsto (fun D:ℕ=>(E D x a y b:ℝ)/2^D) atTop (𝓝 0) := by
    refine squeeze_zero (fun _=>by positivity) (fun D=>?_) u
    rw [←mul_div_assoc,←mul_div_assoc,←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast ambas p D x h y j
  have t := v.const_sub 1
  rw [sub_zero] at t
  refine t.congr ?_
  intro D
  have g : (E D x a y b:ℝ)+#(bien D x a y b)=2^D := by exact_mod_cast total D x a y b
  change 1-(E D x a y b:ℝ)/2^D=(#(bien D x a y b):ℝ)/2^D
  field_simp
  linarith

theorem factoriza (v : Mismo a b) :
    ∃ h j k : ℕ, a=3^h*k ∧ b=3^j*k := by
  obtain ⟨p,q,g⟩ := v
  rcases le_total p q with l|l
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [pow_add,mul_assoc] at g
    exact ⟨m,0,b,Nat.eq_of_mul_eq_mul_left (by positivity) g,by simp⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,mul_assoc] at g
  exact ⟨0,m,a,by simp,Nat.eq_of_mul_eq_mul_left (by positivity) g.symm⟩

theorem limite (p : Odd a) (v : Mismo a b) (x y : ℕ) :
    Tendsto (fraccion x a y b) atTop (𝓝 1) := by
  obtain ⟨h,j,k,rfl,rfl⟩ := factoriza v
  exact base (Nat.odd_mul.mp p).2 _ _ _ _

theorem imposible (v : ¬Mismo a b) (x y D : ℕ) : bien D x a y b=∅ := by
  apply eq_empty_of_forall_notMem
  intro r g
  have w := (mem_filter.mp g).2
  exact v ⟨_,_,congrArg Prod.snd w⟩

theorem alternativa (p : Odd a) (x y : ℕ) :
    Tendsto (fraccion x a y b) atTop (𝓝 1) ↔ Mismo a b := by
  refine ⟨fun g=>?_,fun v=>limite p v x y⟩
  by_contra v
  have t : Tendsto (fraccion x a y b) atTop (𝓝 0) := by
    have h : fraccion x a y b=fun _=>0 := by ext D;simp [fraccion,imposible v]
    rw [h];exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique g t)

end
end CodexBGaoRectas
#print axioms CodexBGaoRectas.gao
#print axioms CodexBGaoRectas.gao_siguiente
#print axioms CodexBGaoRectas.limite
#print axioms CodexBGaoRectas.imposible
#print axioms CodexBGaoRectas.alternativa

