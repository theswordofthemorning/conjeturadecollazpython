import CodexBCuentaBloques

/- Codex B · La proporción de casillas binarias que cancelan una
   fila completa tiende a uno. Teorema de límite, sin plazo numérico. -/
namespace CodexBDensidadBloques
open CodexBGaoEnBloque CodexBCuentaBloques Hienas Finset Filter Topology
open scoped Classical
noncomputable section

def fraccion (u b k : ℕ) := ((bien u b k).card:ℝ)/2^k

theorem diferencia (d : ℕ) : 1-dbarra d=((fallos d).card:ℝ)/2^d := by
  have h : ((fallos d).card:ℝ)+(aciertos d).card=2^d := by
    exact_mod_cast sumaGao d
  change 1-((aciertos d).card:ℝ)/2^d=_
  field_simp
  linarith

theorem complemento (u b k : ℕ) :
    1-fraccion u b k=((mal u b k).card:ℝ)/2^k := by
  have h : ((bien u b k).card:ℝ)+(mal u b k).card=2^k := by
    exact_mod_cast sumaFilas u b k
  unfold fraccion
  field_simp
  linarith

theorem cota (u b k : ℕ) :
    0≤1-fraccion u b k ∧ 1-fraccion u b k≤(u:ℝ)*2^b*(1-dbarra (b+k)) := by
  rw [complemento,diferencia,pow_add]
  refine ⟨by positivity,?_⟩
  have e : ((mal u b k).card:ℝ)≤u*((fallos (b+k)).card:ℝ) := by
    exact_mod_cast cuenta u b k
  field_simp
  exact e

theorem limite (u b : ℕ) : Tendsto (fraccion u b) atTop (𝓝 1) := by
  have h : Tendsto dbarra atTop (𝓝 1) := GaoLiteral.conjetura_gao_literal.1
  have t : Tendsto (fun k:ℕ=>b+k) atTop atTop :=
    tendsto_atTop_mono (fun _=>Nat.le_add_left _ _) tendsto_id
  have a := ((h.comp t).const_sub 1).const_mul ((u:ℝ)*2^b)
  rw [sub_self,mul_zero] at a
  have g : Tendsto (fun k=>1-fraccion u b k) atTop (𝓝 0) :=
    squeeze_zero (fun k=>(cota u b k).1) (fun k=>(cota u b k).2) a
  simpa using g.const_sub 1

theorem todo : Tendsto (fraccion 9 16) atTop (𝓝 1) := limite 9 16

end
end CodexBDensidadBloques
#print axioms CodexBDensidadBloques.diferencia
#print axioms CodexBDensidadBloques.cota
#print axioms CodexBDensidadBloques.limite
#print axioms CodexBDensidadBloques.todo
