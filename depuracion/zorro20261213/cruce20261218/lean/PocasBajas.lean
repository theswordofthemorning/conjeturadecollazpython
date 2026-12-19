import CorteDoble

/-!
  Tras el primer cruce sólo quedan tres índices pequeños, con
  independencia del tamaño de la raíz. Se cuentan los descartes
  y se resta su presupuesto antes de elegir los tiempos.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzPosDens Gate Passage Ceiling Five
variable {t N B z U M : ℕ} {S : Finset ℕ}
variable {θ : Prop} {l : BWord} {P : ℝ}
open Real
local notation "tr" => (2^1200:ℕ)
local notation "tope" => (414854:ℕ)
local notation "bits" => (17056:ℕ)
variable {f : Ficha} {I J : Finset Ficha}

theorem pocas (hd : D+1≤2^19) (h : Lote u (D+1) D x e J) : J.card ≤ 2^60 := by
  let W := range (D+1) ×ˢ (range (2*D+19+1) ×ˢ range (D+1))
  let f' := fun f : Ficha => (f.1,f.2.1,f.2.2%(D+1))
  have hh : ∀ f ∈ J, f' f ∈ W := by
    intro f hf
    obtain ⟨hr,hb⟩ := (h f hf).1
    have he : f.2.1 ≤ 2*f.1+19 := by
      have hb' : Banda u f.2.2 f.1 f.2.1 (2^19) := ⟨hb.digito,hb.camino,hb.izq,
        hb.der.trans (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl hd))⟩
      exact hb'.tiempo
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr),
      mem_product.mpr ⟨mem_range.mpr (show f.2.1<2*D+19+1 by omega),mem_range.mpr (Nat.mod_lt _ (by omega))⟩⟩
  have hi : Set.InjOn f' (J : Set Ficha) := by
    rintro ⟨r,d,x'⟩ hx ⟨r',d',y'⟩ hy hv
    obtain ⟨rfl,hk⟩ := Prod.mk.inj hv
    obtain ⟨rfl,he⟩ := Prod.mk.inj hk
    have he' : x'=y' := distinta le_rfl (h _ hx).1.2 (h _ hy).1.2 he
    rw [he']
  refine (card_le_card_of_injOn f' hh hi).trans ?_
  unfold W
  rw [card_product,card_product,card_range,card_range]
  have he : 2*D+19+1 ≤ 2^22 := by omega
  exact (Nat.mul_le_mul hd (Nat.mul_le_mul he hd)).trans (by decide)

theorem resta (hl : J.card ≤ 2^60)
    (h : budget (2^bits) tope 1 ≤ I.card*precio tope bits + J.card*(1/2^76)) :
    2^17041 ≤ I.card := by
  have hj : (J.card:ℝ)*(1/2^76) ≤ 1/2 := by
    have hj' : (J.card:ℝ) ≤ 2^60 := by exact_mod_cast hl
    linarith only [hj']
  rw [← inicial] at h
  have hi : (1:ℝ) ≤ 0.0285*tope - bits*log 2 := by
    push_cast
    linarith only [log_two_lt_d9]
  have ha : (1:ℝ)/2 ≤ I.card*precio tope bits := by linarith only [hi,h,hj]
  rw [precio,← mul_div_assoc,le_div_iff₀ (by positivity),show 17056=17041+15 by decide,pow_add] at ha
  push_cast at ha
  have hh : (2:ℝ)^17041 ≤ I.card := by
    generalize (2:ℝ)^17041 = s at *
    linarith only [ha,Nat.cast_nonneg (α:=ℝ) I.card]
  exact_mod_cast hh

theorem bastan (hv : Etiquetas v) (hu : u%3=2) (hh : Espacio u B) :
    ∃ I : Finset Ficha, Lote u (2^19000) tope u 0 I ∧ (∀ f∈I, Bueno u B f) ∧ 2^17041≤I.card := by
  obtain ⟨I,J,hI,hJ,hb,h⟩ := inicio_doble hv hu hh
  exact ⟨I,hI,hb,resta (pocas (by decide) hJ) h⟩

#print axioms pocas
#print axioms resta
#print axioms bastan

end
end Ratón.Tronco
