import VisitaUniforme
import CotaUna

/-! Coste de una visita de alguna pareja de la lista al intervalo de
  diferencias 0,…,b. La unión se utilizará sólo con una lista corta. -/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}
variable {b J e h : ℕ}

def visita (b : ℕ) (A : SetP) :=
  ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ gap p q ≤ b

def marcaLista (b : ℕ) (A : SetP) (k u : ℕ) : ℝ :=
  if visita b (A.image (walk k u)) then 1 else 0

def prob (b : ℕ) (A : SetP) (k : ℕ) := media (marcaLista b A) k
def ventana (b J : ℕ) (A : SetP) (t : ℕ) := ∑ j ∈ range J, prob b A (t+j)

theorem prob_pos (b : ℕ) (A : SetP) (k : ℕ) : 0 ≤ prob b A k := by
  unfold prob media marcaLista
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

theorem ventana_le (b J : ℕ) (A : SetP) (k : ℕ) : ventana b J A k ≤ J := by
  have h (i : ℕ) : prob b A i ≤ 1 := by
    have hu : ∑ u ∈ range (2^i), marcaLista b A i u ≤ ∑ _ ∈ range (2^i:ℕ), (1:ℝ) := by
      refine sum_le_sum fun u _ => ?_
      unfold marcaLista
      split <;> norm_num
    unfold prob media
    rw [div_le_iff₀ (by positivity),one_mul]
    simpa using hu
  exact (sum_le_sum (s:=range J) (fun j _ => h (k+j))).trans_eq (by simp)

theorem gira_ventana (b : ℕ) (A : SetP) (k : ℕ) :
    2*prob b A (k+1) = prob b (push A 0) k + prob b (push A 1) k := by
  have he (u c : ℕ) (hc : c<2) :
      marcaLista b A (k+1) (2*u+c) = marcaLista b (push A c) k u := by
    have h : walk (k+1) (2*u+c) = walk k u ∘ adv c := funext (walk_low _ _ _ hc)
    rw [marcaLista,h,push,marcaLista,image_image]
  have h (u : ℕ) : marcaLista b A (k+1) (2*u) = marcaLista b (push A 0) k u :=
    he u 0 (by decide)
  unfold prob media
  rw [pow_succ' (2:ℕ),split_bits,pow_succ' (2:ℝ)]
  simp only [h,he _ 1 (by decide)]
  ring

theorem corre (b J : ℕ) (A : SetP) (k : ℕ) :
    2*ventana b J A (k+1) = ventana b J (push A 0) k + ventana b J (push A 1) k := by
  unfold ventana
  rw [mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [Nat.succ_add,gira_ventana]

theorem muestra_par (b : ℕ) (A : SetP) (k u : ℕ) :
    marcaLista b A k u ≤ ∑ z ∈ A ×ˢ A, ∑ i ∈ range (b+1),
      (Parejas.marca i (walk k u z.1) (walk k u z.2):ℝ) := by
  unfold marcaLista
  split
  · rename_i h
    obtain ⟨p,hp,q,hq,hd,hg⟩ := h
    obtain ⟨p',hp',rfl⟩ := mem_image.mp hp
    obtain ⟨q',hq',rfl⟩ := mem_image.mp hq
    refine le_trans ?_ (single_le_sum
      (fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (show (p',q') ∈ A ×ˢ A from mem_product.mpr ⟨hp',hq'⟩))
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.cast_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le hg)))
    simp [Parejas.marca,hd]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem riesgo (b : ℕ) (A : SetP) (k : ℕ) :
    prob b A k ≤ ∑ z ∈ A ×ˢ A, ∑ i ∈ range (b+1), Parejas.peso i k z.1 z.2 := by
  unfold prob media
  refine (div_le_div_of_nonneg_right (sum_le_sum (s:=range (2^k)) (fun u _ =>
    muestra_par b A k u)) (by positivity : 0≤(2:ℝ)^k)).trans_eq ?_
  rw [sum_comm,sum_div]
  exact sum_congr rfl fun z _ => by rw [sum_comm,sum_div]; rfl

theorem precio_ventana (b J : ℕ) (h : Valid A x) :
    ventana b J A 0 ≤ ((A.card:ℝ)^2*(1+12*b))*(centro+8100+2*mass A x+b) := by
  have ha (z : Pt × Pt) (hz : z ∈ A ×ˢ A) :
      ∑ j ∈ range J, ∑ i ∈ range (b+1), Parejas.peso i j z.1 z.2 ≤
        (1+12*(b:ℝ))*(centro+8100+2*mass A x+b) := by
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    have hc (i : ℕ) (hi : i ∈ range (b+1)) :
        ∑ j ∈ range J, Parejas.peso i j z.1 z.2 ≤
          (Parejas.tasa i:ℝ)*(centro+8100+2*mass A x+b) := by
      have hb : i ≤ b := Nat.le_of_lt_succ (mem_range.mp hi)
      exact (sobre_par _ _ (h _ hp) (h _ hq)).trans ((tope_par ..).trans
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (tamano hp hq x))
          (by exact_mod_cast hb)) (by positivity)))
    rw [sum_comm]
    refine (sum_le_sum hc).trans ?_
    rw [←sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by have := centro_pos; have := masa_pos A x; positivity)
    exact_mod_cast Parejas.tasa_suma b
  simp only [ventana,zero_add]
  refine (sum_le_sum fun j _ => riesgo b A j).trans ?_
  rw [sum_comm]
  refine (sum_le_sum ha).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_product]
  push_cast
  ring

end
#print axioms ventana_le
#print axioms gira_ventana
#print axioms corre
#print axioms riesgo
#print axioms precio_ventana
end Listas
