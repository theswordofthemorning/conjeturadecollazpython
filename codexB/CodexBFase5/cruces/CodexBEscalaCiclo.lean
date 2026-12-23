import CodexBRedondeoEncuentro
import CodexBExtremoReloj

/- Codex B · El desfase mínimo, normalizado por log(x)/log(4/3),
   en cualquier clase que entra en un ciclo. -/
namespace CodexBEscalaCiclo
open CodexBMargenMinimo CodexBVueltaAtajo CodexBInvarianteEncuentro
open CodexBPerfilEncuentro CodexBRedondeoEncuentro CodexBUmbralEncuentro
open CodexBRelojCiclico CodexBEscalaFechaPeso CodexBCasiEnClase
open Salidas Reinicios Real Filter Topology IgualdadIdentitaria
noncomputable section
variable {x z h w d e s : ℕ} {ε A D J' B L : ℝ}

def razon (h w : ℕ) := (2*(w:ℝ)-h)/((h:ℝ)+w)

theorem aproxima (p : 0<A) (r : 0≤D) (u : |escala*J'-D|≤A*L)
    (t : |J'|≤A*B) (q : A*B≤|J'|+A^2) :
    |escala*B-D/A|≤L+escala*A := by
  have g := CodexBEscalaFechaPeso.pos
  have b := (abs_abs_sub_abs_le (escala*J') D).trans u
  rw [abs_mul,abs_of_pos g,abs_of_nonneg r] at b
  have a := abs_le.mp b
  have e := mul_le_mul_of_nonneg_left t g.le
  have j := mul_le_mul_of_nonneg_left q g.le
  apply le_of_mul_le_mul_left _ p
  rw [←abs_of_pos p,←abs_mul,abs_of_pos p,mul_sub,mul_div_cancel₀ _ p.ne']
  exact abs_le.mpr ⟨by linarith only [a,e,mul_nonneg g.le (sq_nonneg A)],by linarith only [a,j]⟩

theorem estima (v : Vuelta z h w) (l : h≤2*w) (u : Perfil z ε x) :
    |escala*minimo z x-razon h w*log x|≤ε*log x+escala*((h:ℝ)+w) := by
  obtain ⟨d,e,t,r,j⟩ := u
  have q : 0<(h:ℝ)+w := by have := v.1;positivity
  have b : 0≤2*(w:ℝ)-h := sub_nonneg.mpr (by exact_mod_cast l)
  rw [razon,div_mul_eq_mul_div]
  apply aproxima q (mul_nonneg b (log_natCast_nonneg x)) _ (cota v t) (cota_sup v t)
  have a := det_le (Nat.cast_nonneg h) (Nat.cast_nonneg w) r j
  convert a using 2
  unfold J
  ring

theorem tasa (v : Vuelta z h w) (l : h≤2*w) : Tasa z (razon h w) := by
  intro δ p
  have r : 0<δ/2 := by linarith
  apply (perfil z r).desde
  filter_upwards [(sube r).eventually (eventually_ge_atTop (escala*((h:ℝ)+w)))] with i t
  intro _ u
  exact (estima v l u).trans (by linarith only [t])

theorem ciclo (v : 0<z) (p : 0<largo z s) : Tasa z (razon (H z s) (W z s)) :=
  tasa (a_atajo p) (CodexBCotaCiclo.superior v _)

theorem uno (v : 0<z) (p : Identicos z 1) : Tasa z 0 := by
  obtain ⟨s,q,t,r⟩ := CodexBExtremoReloj.raiz p
  have g := ciclo v (show 0<largo z s by omega)
  rw [t,r,show razon 2 1=0 by norm_num [razon]] at g
  exact g

end
end CodexBEscalaCiclo
#print axioms CodexBEscalaCiclo.aproxima
#print axioms CodexBEscalaCiclo.estima
#print axioms CodexBEscalaCiclo.ciclo
#print axioms CodexBEscalaCiclo.uno
