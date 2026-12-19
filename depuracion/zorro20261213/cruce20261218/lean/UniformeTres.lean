import MilUno

/-! Una cota común para cada terna de partículas de una lista.
  Entra linealmente la masa de Banthia, que sí contrae al promediar. -/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}

def inicio := ⌈K⌉₊
def C := peso inicio*(20*inicio+500)

theorem inicia : K ≤ (inicio:ℝ) := Nat.le_ceil _

theorem inicial : 100 ≤ (inicio:ℝ) := K_grande.trans inicia

theorem Cpos : 0<C := mul_pos (peso_pos _) (by positivity)

theorem masa_pos (A : SetP) (x : ℝ) : 0 ≤ mass A x :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem tamano (hp : p ∈ A) (hq : q ∈ A) (x : ℝ) : size x p q ≤ 2*mass A x := by
  have h (u : Pt) (hu : u ∈ A) : Real.sqrt (v x u) ≤ mass A x :=
    single_le_sum (fun _ _ => Real.sqrt_nonneg _) hu
  unfold size
  linarith only [h p hp,h q hq]

theorem nivel (hl : Levels A N) (hp : p ∈ A) (hq : q ∈ A) :
    (gap p q:ℝ) ≤ N := by
  have := hl p hp
  have := hl q hq
  exact_mod_cast (show gap p q ≤ N by unfold gap Nat.dist; omega)

theorem deuda_le (hn : 1 ≤ (N:ℝ)) (hl : Levels A N) (hp : p ∈ A)
    (hq : q ∈ A) (hr : r ∈ A) (x : ℝ) :
    1+deuda x p q r ≤ 16*N*(1+mass A x) := by
  have h0 := masa_pos A x
  have hh {s : ℝ} (hs : 0 ≤ s) (hs' : s≤1) {u w : Pt} (hu : u ∈ A) (hw : w ∈ A) :
      pago s x u w ≤ 1+mass A x := by
    have := size_nonneg x u w
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hs hs')).trans ?_
    linarith only [h0,tamano hu hw x]
  have hs {s : ℝ} (hs : 0≤s) (hs' : s≤1) : sumap s x p q r ≤ 3*(1+mass A x) := by
    unfold sumap
    linarith only [hh hs hs' hp hq,hh hs hs' hq hr,hh hs hs' hr hp]
  have hd : perimetro p q r+1 ≤ 4*N := by
    unfold perimetro
    linarith only [hn,nivel hl hp hq,nivel hl hq hr,nivel hl hr hp]
  have h := mul_le_mul hd (hs (by norm_num : (0:ℝ)≤0.99) (by norm_num))
    (pago_total ..) (by positivity)
  unfold deuda
  linarith only [h,hs (by norm_num : (0:ℝ)≤0.994) (by norm_num),
    mul_le_mul_of_nonneg_right hn (by positivity : 0≤1+mass A x),h0]

theorem uniforme (hn : 1 ≤ (N:ℝ)) (hl : Levels A N) (hp : p ∈ A)
    (hq : q ∈ A) (hr : r ∈ A) (h : p.1≤q.1) (i : q.1≤r.1) (x : ℝ) :
    peso inicio*((inicio:ℝ)+(area p q r:ℝ)+precio x p q r+cuota inicio p q r) ≤
      C*N^4*(1+mass A x) := by
  let T := (N:ℝ)^4*(1+mass A x)
  have hv := masa_pos A x
  have hT : (N:ℝ)^4 ≤ T := le_mul_of_one_le_right (by positivity) (by linarith)
  have h2 : (N:ℝ)^2 ≤ T := (pow_le_pow_right₀ hn (by decide : 2≤4)).trans hT
  have h3 : 1 ≤ T := (one_le_pow₀ hn).trans hT
  have hs : S p q r ≤ 3*T := by
    simp only [S,suma]
    linarith only [h2,pow_le_pow_left₀ (by positivity) (nivel hl hp hq) 2,
      pow_le_pow_left₀ (by positivity) (nivel hl hq hr) 2,
      pow_le_pow_left₀ (by positivity) (nivel hl hr hp) 2]
  have hf : F p q r ≤ 3*T := by
    simp only [F,suma]
    linarith only [hT,pow_le_pow_left₀ (by positivity) (nivel hl hp hq) 4,
      pow_le_pow_left₀ (by positivity) (nivel hl hq hr) 4,
      pow_le_pow_left₀ (by positivity) (nivel hl hr hp) 4]
  have hc : cuota inicio p q r ≤ T := by
    have hq := div_le_self (mul_nonneg (by norm_num : (0:ℝ)≤0.025) (Fpos p q r))
      (le_trans (by norm_num) inicial)
    unfold cuota
    linarith only [hq,hf,h3]
  have hu : 1+deuda x p q r ≤ 16*T := by
    refine (deuda_le hn hl hp hq hr x).trans ?_
    unfold T
    rw [mul_assoc]
    gcongr
    exact le_self_pow₀ hn (by decide)
  have hd := mul_le_mul inicia hu (add_nonneg zero_le_one (deuda_pos _ _ _ _))
    (Nat.cast_nonneg _)
  rw [C,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (peso_pos _).le
  change _ ≤ (20*(inicio:ℝ)+500)*T
  linarith only [tope_total h i x,hd,hs,hc,h3,
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) inicio),
    Nat.cast_nonneg (α:=ℝ) inicio]

theorem cualquier (hn : 1 ≤ (N:ℝ)) (hl : Levels A N) (hv : Valid A x) (hp : p ∈ A)
    (hq : q ∈ A) (hr : r ∈ A) (ha : 0≤a) (hj : a^1000 ≤ (1:ℝ)+j) :
    (1+(j:ℝ))*a*costo j p q r ≤ C*N^4*(1+mass A x) := by
  obtain ⟨b,hb,c,hc,d,hd,h1,h2,he⟩ := orden_costo hp hq hr
  rw [he]
  have hw : (1:ℝ)+j ≤ inicio+(j:ℝ) := by linarith only [inicial]
  have ht := potencia_mil ha (hj.trans hw)
  have hv' : correctas x b c d := ⟨hv b hb,hv c hc,hv d hd⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hw ht ha (by positivity))
    (costo_pos j b c d)).trans ((cola h1 h2 hv' inicia j).trans (uniforme hn hl hb hc hd h1 h2 x))

end
#print axioms Cpos
#print axioms tamano
#print axioms deuda_le
#print axioms uniforme
#print axioms cualquier
end Listas
