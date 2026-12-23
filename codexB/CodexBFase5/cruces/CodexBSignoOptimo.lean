import CodexBFechaInevitable

/- Codex B · El signo de las diferencias en todas las citas óptimas.
   En la clase con ciclo los dos márgenes se compensan a primer orden.
   En fuga se conservan los dos con el mismo signo. -/
namespace CodexBSignoOptimo
open Real Filter Topology Salidas Reinicios CodexBPerfilEncuentro
open CodexBEscalaFechaPeso CodexBCasiEnClase CodexBInvarianteEncuentro
open CodexBVueltaAtajo CodexBMargenMinimo CodexBEscalaCiclo
open CodexBRedondeoEncuentro
open CodexBEntrada (Repite)
noncomputable section
variable {x z h w i j : ℕ} {p q δ ε : ℝ}

def Optima (z x i j : ℕ) := iterar i x=iterar j z ∧ gasto x z i j=minimo z x
def Direccion (z : ℕ) (p q δ : ℝ) (x : ℕ) :=
  ∀ i j, Optima z x i j →
    |escala*tiempo i j-p*log x|≤δ*log x ∧ |escala*impares x z i j-q*log x|≤δ*log x

theorem algebra {a b M U V Q E : ℝ} (l : 0<a) (r : 0<b) (s : a≤2*b) (t : b≤2*a)
    (v : |M-Q|≤E) (u : |U|≤M) (g : |V|≤M)
    (y : |(b*U-a*V)-(a+b)*Q|≤(a+b)*E) :
    |U-Q|≤7*E ∧ |V-(-Q)|≤7*E := by
  have h := abs_le.mp v
  have f := abs_le.mp u
  have k := abs_le.mp g
  have j := (abs_le.mp y).1
  have n := (abs_nonneg _).trans v
  have A : b*U≥b*(Q-5*E) := by
    linarith only [j,mul_le_mul_of_nonneg_left k.1 l.le,
      mul_le_mul_of_nonneg_left h.2 l.le,mul_le_mul_of_nonneg_right s n]
  have B : a*V≤a*(-Q+5*E) := by
    linarith only [j,mul_le_mul_of_nonneg_left f.2 r.le,
      mul_le_mul_of_nonneg_left h.2 r.le,mul_le_mul_of_nonneg_right t n]
  have c := le_of_mul_le_mul_left A r
  have d := le_of_mul_le_mul_left B l
  constructor <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem det (v : Vuelta z h w) (g : Perfil z ε x) (t : iterar i x=iterar j z) :
    |escala*J h w x z i j-((h:ℝ)+w)*(razon h w*log x)|≤((h:ℝ)+w)*(ε*log x) := by
  obtain ⟨d,e,f,a,b⟩ := g
  have c : 0<(h:ℝ)+w := by have := v.1;positivity
  rw [constante v t f,←mul_assoc,razon,mul_div_cancel₀ _ c.ne']
  convert det_le (Nat.cast_nonneg h) (Nat.cast_nonneg w) a b using 2
  unfold J
  ring

theorem orienta (v : Vuelta z h w) (r : 0<w) (s : h≤2*w) (t : w≤2*h)
    (f : Perfil z ε x) (a : |escala*minimo z x-razon h w*log x|≤ε*log x) :
    Direccion z (razon h w) (-razon h w) (7*ε) x := by
  intro i j g
  have b : |tiempo i j|≤(minimo z x:ℝ) ∧ |impares x z i j|≤(minimo z x:ℝ) := by
    rw [←g.2,lectura]
    exact ⟨le_max_left _ _,le_max_right _ _⟩
  have d := det v f g.1
  have l := CodexBEscalaFechaPeso.pos
  have h1 := v.1
  rw [mul_assoc 7,neg_mul]
  apply algebra (a:=(h:ℝ)) (b:=(w:ℝ)) (by exact_mod_cast h1) (by exact_mod_cast r)
    (by exact_mod_cast s) (by exact_mod_cast t) a
  · rw [abs_mul,abs_of_pos l]
    exact mul_le_mul_of_nonneg_left b.1 l.le
  · rw [abs_mul,abs_of_pos l]
    exact mul_le_mul_of_nonneg_left b.2 l.le
  convert d using 3
  unfold J
  ring

theorem ciclica (v : Vuelta z h w) (r : 0<w) (s : h≤2*w) (t : w≤2*h)
    (p : 0<δ) : Casi z (Direccion z (razon h w) (-razon h w) δ) := by
  have b : 0<δ/7 := by linarith
  apply ((perfil z b).y (tasa v s _ b)).para
  intro n _ g
  have c := orienta v r s t g.1 g.2
  rwa [show 7*(δ/7)=δ by ring] at c

theorem libre (v : ¬Repite z) (p : 0<δ) : Casi z (Direccion z 2 1 δ) := by
  apply (perfil z p).para
  rintro n _ ⟨i,j,h,a,b⟩ d e g
  obtain ⟨u,w⟩ := CodexBMargenMinimo.libre v g.1 h
  rw [u,w,one_mul]
  exact ⟨a,b⟩

end
end CodexBSignoOptimo
#print axioms CodexBSignoOptimo.det
#print axioms CodexBSignoOptimo.orienta
#print axioms CodexBSignoOptimo.ciclica
#print axioms CodexBSignoOptimo.libre
