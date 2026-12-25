import CodexBAvocetasLaSumaDeLosCostesDeTodosLosImpares

/- Codex B · R2160 · Avocetas. Se pueden sumar simultáneamente
los costes de los cortes de todos los orígenes permanentes de
coordenada acotada, sobre todos los tritos y con fechas distintas. -/
namespace CodexBAvocetasUnPresupuestoComunParaTodosLosPermanentes
open Finset
open CodexBPermanentePrecio (Permanente)
open CodexBAvocetasLaCoordenadaLimiteDeUnaFuga (punto)
open CodexBAvocetasUnSoloCortePorCentroEnTodasLasFechas (Corte unico)
open CodexBAvocetasElCosteEsElCuadradoDeUnCociente (cociente cotas_corte)
open CodexBAvocetasLaSumaDeLosCostesDeTodosLosImpares (coste parcial)

noncomputable section
variable {x j d u i b : ℕ}

def cargo (j d u : ℕ) : ℝ := ((2:ℝ)^j*3^u/2^d)^2

theorem localiza (a : Permanente x) (p : punto x≤2*b)
    (t : 0<u) (h : Corte x (2*i+1) j d u) : cargo j d u≤coste b i := by
  have g : 0<2*i+1 := by omega
  obtain ⟨q,r,s⟩ := cotas_corte a g t h
  push_cast at s
  have z := q.trans r
  rw [cargo,cociente a g h,coste]
  refine le_min ?_ ?_
  · have f := (div_le_one z).mpr r.le
    nlinarith [div_pos q z]
  have e : punto x / punto (2*i+1) ≤ 2*b/(2*(i:ℝ)+1) :=
    (div_le_div_iff₀ z (by positivity)).mpr (mul_le_mul p s (by positivity) (by positivity))
  exact pow_le_pow_left₀ (div_pos q z).le e 2

theorem total {α : Type} (S : Finset α) (x i j d u : α → ℕ)
    (p : 0<b) (a : ∀l ∈ S,Permanente (x l))
    (v : ∀l ∈ S,punto (x l)≤2*b) (t : ∀l ∈ S,0<u l)
    (h : ∀l ∈ S,Corte (x l) (2*i l+1) (j l) (d l) (u l))
    (f : ∀l ∈ S,∀m ∈ S,x l=x m → u l=u m → i l=i m → l=m) :
    (∑l ∈ S,cargo (j l) (d l) (u l))≤2*(b:ℝ) := by
  have w : Set.InjOn i S := by
    intro l hl m hm e
    have c := h l hl
    change i l=i m at e
    rw [e] at c
    obtain ⟨r,s,_⟩ := unico (a l hl) (a m hm) c (h m hm)
    exact f l hl m hm r s e
  have z := parcial p (S.image i)
  rw [sum_image w] at z
  exact le_trans (sum_le_sum (fun l hl=>localiza (a l hl) (v l hl) (t l hl) (h l hl))) z

end
end CodexBAvocetasUnPresupuestoComunParaTodosLosPermanentes
#print axioms CodexBAvocetasUnPresupuestoComunParaTodosLosPermanentes.localiza
#print axioms CodexBAvocetasUnPresupuestoComunParaTodosLosPermanentes.total
