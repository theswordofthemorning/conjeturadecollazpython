import VicunasMenores
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace LlegadasComunes

open VicunasMenores

/-- Anteponer mitades conserva el extremo y el número de salidas impares. -/
theorem elevar (k l o : ℕ) :
    I (k+l) (2^k*o)=I l o ∧ S (k+l) (2^k*o)=S l o := by
  have hi : I k (2^k*o)=o := by
    induction k with
    | zero => simp [I]
    | succ k ih =>
      have e : 2^(k+1)*o=2*(2^k*o) := by rw [pow_succ]; ring
      simpa [I,e,T] using ih
  simpa [pares_al_inicio,hi] using dividir k l (2^k*o)

/-- Cualquier familia de intervalos de ancho positivo con extremos derechos
densos después de cualquier índice permite elegir tantos orígenes distintos
como se desee, con un subintervalo común dentro de la ventana pedida. -/
theorem intervalos_anidados (centro ancho : ℕ → ℝ) (positivo : ∀ r, 0<ancho r)
    (denso : ∀ R : ℕ, ∀ a b : ℝ, 0≤a → a<b → b≤1 →
      ∃ r≥R, a<centro r ∧ centro r<b)
    (m R : ℕ) (a b : ℝ) (ha : 0≤a) (hab : a<b) (hb : b≤1) :
    ∃ (e f : ℝ) (ls : List ℕ), a≤e ∧ e<f ∧ f≤b ∧ ls.length=m ∧ ls.Nodup ∧
      ∀ r∈ls, R≤r ∧ centro r-ancho r≤e ∧ f≤centro r := by
  induction m generalizing a b R with
  | zero =>
    exact ⟨a,b,[],le_rfl,hab,le_rfl,rfl,List.nodup_nil,by simp⟩
  | succ m ih =>
    obtain ⟨r,hr,har,hrb⟩ := denso R a b ha hab hb
    let z := max a (centro r-ancho r)
    have haz : a≤z := le_max_left _ _
    have hzr : z<centro r := max_lt har (sub_lt_self _ (positivo r))
    obtain ⟨e,f,ls,hze,hef,hfr,hlen,hnd,ht⟩ :=
      ih (r+1) z (centro r) (ha.trans haz) hzr (le_of_lt (hrb.trans_le hb))
    have hn : r ∉ ls := by
      intro h
      have hh := (ht r h).1
      omega
    refine ⟨e,f,r::ls,haz.trans hze,hef,hfr.trans (le_of_lt hrb),by simp [hlen],
      List.nodup_cons.mpr ⟨hn,hnd⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with h|h
    · subst j
      exact ⟨hr,(le_max_right _ _).trans hze,hfr⟩
    · obtain ⟨h₁,h₂⟩ := ht j h
      exact ⟨by omega,h₂⟩

/-- Si los aumentos sucesivos están acotados, una sucesión no acotada
alcanza un valor a distancia menor que B sobre cada umbral por encima del inicial. -/
theorem escalas (f : ℕ → ℕ) (B H : ℕ) (inicio : f 0<H)
    (salto : ∀ i, f (i+1) ≤ f i+B) (alcanza : ∃ i, H≤f i) :
    ∃ i, H≤f i ∧ f i<H+B := by
  classical
  let j := Nat.find alcanza
  have hj : H≤f j := Nat.find_spec alcanza
  cases h : j with
  | zero => rw [h] at hj; omega
  | succ i =>
    have hip : i<Nat.find alcanza := by change i<j; omega
    have hi := Nat.find_min alcanza hip
    change ¬H≤f i at hi
    exact ⟨i+1,by simpa [h] using hj,by have := salto i; omega⟩

/-- Cada coste w(i) aparece en las i+1 colas que empiezan a tiempo de incluirlo. -/
theorem peso_de_las_colas (R : ℕ) (w : ℕ → ℝ) :
    ∑ r ∈ Finset.range R, ∑ i ∈ Finset.range R, (if r≤i then w i else 0) =
      ∑ i ∈ Finset.range R, ((i+1 : ℕ) : ℝ)*w i := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hr : ((Finset.range R).filter (fun r => r≤i)) = Finset.range (i+1) := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_range] at *
    omega
  rw [← Finset.sum_filter,hr]
  simp

/-- Las razones y/x y (2y)/x no caben juntas en el margen de Pandas. -/
theorem unicidad_de_escala (x y : ℕ) (h : 16*x < 19*y) (h' : 16*(2*y)<19*x) : False := by
  omega

/-- Un divisor impar común de dos diferencias de llegada divide la distancia
de las semillas después de quitar su escala binaria común. -/
theorem divisor_del_exceso (K a d y u v g : ℕ) (hy : y=2^K*a+u)
    (hz : y=2^K*(a+d)+v) (hg : Odd g) (hu : g∣u) (hv : g∣v) : g∣d := by
  rw [Nat.mul_add] at hz
  have hs : u-v=2^K*d := by omega
  have hp := Nat.dvd_sub hu hv
  rw [hs] at hp
  exact ((Nat.coprime_two_right.mpr hg).pow_right K).dvd_of_dvd_mul_left hp

def subida (m t y : ℕ) : Prop :=
  (I t m=y) ∧ (m<y) ∧ (3^(S t m)<2^t) ∧ (2^t<2*3^(S t m))

instance (m t y : ℕ) : Decidable (subida m t y) := by unfold subida; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cuatro_hacia_4616 :
    subida 4513 92 4616 ∧ subida 4580 73 4616 ∧
    subida 4354 65 4616 ∧ subida 4544 46 4616 ∧
    I 21 4513=1145 ∧ I 7 1145=2177 ∧ I 24 2177=71 := by decide

end LlegadasComunes

#print axioms LlegadasComunes.elevar
#print axioms LlegadasComunes.intervalos_anidados
#print axioms LlegadasComunes.escalas
#print axioms LlegadasComunes.peso_de_las_colas
#print axioms LlegadasComunes.unicidad_de_escala
#print axioms LlegadasComunes.divisor_del_exceso
#print axioms LlegadasComunes.cuatro_hacia_4616
