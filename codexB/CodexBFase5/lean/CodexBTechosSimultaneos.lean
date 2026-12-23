import CodexBCostoConjunto

/- Codex B · Un mismo conjunto de techos de suma armónica finita
   cubre todos los desfases en todas las clases escogidas. Incluso se
   cobra la multiplicidad cuando varias fallan en el mismo techo. -/
namespace CodexBTechosSimultaneos
open Salidas Finset CodexBCostoConjunto CodexBDesfaseV CodexBCostoDesfase
variable {S : ℕ → Prop} {s : Finset ℕ} {x b n a : ℕ}

theorem altura (p : Separados S) (h : S x) (n : ℕ) : n≤techo x n := by
  have v : #(range (n+1))≤#(range (techo x n+1)) := by
    apply card_le_card_of_injOn (fun i=>iterar i x)
    · exact fun i t=>mem_range.mpr (Nat.lt_succ_of_le (domina x n i (Nat.le_of_lt_succ (mem_range.mp t))))
    exact fun _ _ _ _ e=>(p.distintos h h e).2
  rw [card_range,card_range] at v
  omega

theorem conjunto (p : Separados S) (g : ∀ x∈s, S x) (n a : ℕ)
    (l : ∀ x∈s, ∀ i<n, 32^a≤ iterar i x) :
    (∑ x∈s, costo x n) ≤ (1856/9)*(29/32:ℝ)^a := by
  have q : ∀ z∈s ×ˢ range n, S z.1 := fun _ e=>g _ (mem_product.mp e).1
  have r : ∀ z∈s ×ˢ range n, 32^a≤sitio z :=
    fun _ e=>l _ (mem_product.mp e).1 _ (mem_range.mp (mem_product.mp e).2)
  have t := total p q a r
  rw [sum_product] at t
  exact le_trans (sum_le_sum (fun x h=>cobro (p.pos (g x h)) (altura p (g x h) n))) t

open Classical in
noncomputable def errores (S : ℕ → Prop) (b : ℕ) :=
  ((range (b+1)).filter (fun x=>S x ∧ Desfase x b)).card

def Excepcion (S : ℕ → Prop) (b : ℕ) := ∃ x, S x ∧ Desfase x b

theorem evento : Excepcion S b ↔ 0<errores S b := by
  classical
  unfold errores
  rw [card_pos]
  constructor
  · rintro ⟨x,h,w⟩
    exact ⟨x,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le w.1),h,w⟩⟩
  rintro ⟨x,f⟩
  exact ⟨x,(mem_filter.mp f).2⟩

noncomputable def masa (S : ℕ → Prop) (b : ℕ) : ℝ := errores S b / ((b:ℝ)+1)

open Classical in
theorem columna (S : ℕ → Prop) (h : b<n) :
    masa S b = ∑ x∈(range n).filter S, multa x b := by
  have q : (range (b+1)).filter (fun x=>S x ∧ Desfase x b) =
      ((range n).filter S).filter (fun x=>Desfase x b) := by
    ext x
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨l,f,r⟩
      exact ⟨⟨by omega,f⟩,r⟩
    rintro ⟨⟨_,f⟩,r⟩
    exact ⟨Nat.lt_succ_of_le r.1,f,r⟩
  unfold masa errores multa
  rw [q,←sum_filter,sum_const,nsmul_eq_mul,mul_one_div]

theorem cotas (p : Separados S) (a : ℕ) (l : ∀ ⦃x⦄, S x → ∀ i, 32^a≤ iterar i x)
    (n : ℕ) : (∑ b∈range n, masa S b) ≤ (1856/9)*(29/32:ℝ)^a := by
  classical
  have g : ∀ x∈(range n).filter S, S x := fun _ h=>(mem_filter.mp h).2
  have e := conjunto p g n a (fun _ f i _=>l (g _ f) i)
  unfold costo at e
  rw [sum_comm] at e
  exact le_trans (le_of_eq (sum_congr rfl (fun _ h=>columna S (mem_range.mp h)))) e

theorem suma (p : Separados S) :
    Summable (masa S) ∧ ∑' b, masa S b≤1856/9 := by
  have g (n : ℕ) : (∑ b∈range n, masa S b) ≤ 1856/9 := by
    simpa using cotas p 0 (fun _ h i=>BasesPadres.positivo i _ (p.pos h)) n
  have s := summable_of_sum_range_le (fun _=>by unfold masa;positivity) g
  exact ⟨s,s.tsum_le_of_sum_range_le g⟩

end CodexBTechosSimultaneos

#print axioms CodexBTechosSimultaneos.conjunto
#print axioms CodexBTechosSimultaneos.evento
#print axioms CodexBTechosSimultaneos.cotas
#print axioms CodexBTechosSimultaneos.suma
