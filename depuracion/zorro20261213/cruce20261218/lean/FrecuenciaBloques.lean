import QuinceFases

/-!
  Frecuencia de un diccionario cualquiera, incluso cuando se lee cada
  posible comienzo y dos ventanas consecutivas se solapan.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

variable {P : ℕ → Prop}

def tasa (P : ℕ → Prop) (d : ℕ) := mediaB d (marca P)
def desvio (P : ℕ → Prop) (d x : ℕ) := marca P x-tasa P d

theorem cotas_tasa (P : ℕ → Prop) (d : ℕ) :
    0≤tasa P d ∧ tasa P d≤1 := by
  rw [tasa,proporcion]
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast ((card_filter_le _ _).trans_eq (card_range (2^d)))

theorem centro (hp : ∀ n x, P (2^d*n+x) ↔ P x) :
    Centrada d (desvio P d) := by
  refine ⟨?_,?_,?_⟩
  · intro n r
    exact congrArg (· - tasa P d) (if_congr (hp n r) rfl rfl)
  · unfold desvio tasa mediaB
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity),sub_self,zero_div]
  intro i
  obtain ⟨ha,hb⟩ := cotas_tasa P d
  unfold desvio marca
  rw [abs_le]
  split <;> constructor <;> linarith

theorem exacta (hd : 6≤d) : tasa (copia d) d=15/2^d := by
  rw [tasa,proporcion,seis hd]
  norm_num

theorem suma (f : ℕ → ℝ) (d n x : ℕ) :
    lotes d f n x=∑ j∈range n, f (iterar (d*j) x) := by
  induction n generalizing x with
  | zero => simp [lotes]
  | succ n ih =>
    rw [lotes,ih,sum_range_succ',Nat.mul_zero,iterar,add_comm]
    apply congrArg (· + f x)
    apply sum_congr rfl
    intro j _
    rw [Nat.mul_succ,Nat.add_comm (d*j),tirada]

def puntos (P : ℕ → Prop) (k x : ℕ) := {i∈range k | P (iterar i x)}

theorem ventana (P : ℕ → Prop) (d n x : ℕ) :
    lotes d (desvio P d) n x =
      (#{j∈range n | P (iterar (d*j) x)}:ℝ)-(n:ℝ)*tasa P d := by
  rw [suma]
  unfold desvio marca
  rw [sum_sub_distrib,sum_boole,sum_const,card_range,nsmul_eq_mul]

def equilibrada (P : ℕ → Prop) (d : ℕ) (ε : ℝ) (k x : ℕ) :=
  ∀ i<d, normal d (desvio P d) ε (k-i) (iterar (min k i) x)

theorem finita {α : Type} {Q : α → ℕ → Prop} (S : Finset α)
    (hq : ∀ j ∈ S, Summable (costeQ (Q j))) :
    Summable (costeQ (fun x => ∃ j ∈ S, Q j x)) := by
  induction S using Finset.induction_on with
  | empty => unfold costeQ; simp
  | @insert a s ha ih =>
    simp only [mem_insert,exists_eq_or_imp]
    exact serie_union (hq a (mem_insert_self ..))
      (ih fun i hi => hq i (mem_insert_of_mem hi))

theorem desequilibrio (hp : ∀ n x, P (2^d*n+x) ↔ P x) (hd : 0<d)
    (he : 0<ε) (he' : ε≤2) (hw : Odd w) (c : ℕ) (hm : 0<m) :
    Summable (costeQ (fun x => ¬equilibrada P d ε (plazo m x) (c+w*x))) := by
  unfold equilibrada
  push Not
  simpa only [mem_range] using
    (finita (Q:=fun i x => ¬ normal d (desvio P d) ε (plazo m x-i)
       (iterar (min (plazo m x) i) (c+w*x))) (range d)
       (fun i _ => (centro hp).normalidad hd he he' hw c i hm))

#print axioms cotas_tasa
#print axioms centro
#print axioms exacta
#print axioms suma
#print axioms ventana
#print axioms finita
#print axioms desequilibrio
end
end Baile
