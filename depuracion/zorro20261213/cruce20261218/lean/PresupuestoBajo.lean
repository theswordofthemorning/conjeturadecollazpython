import DescarteBajo

/-!
  El presupuesto individual de una hoja que cruzó el umbral de
  dilatación después de 2048 impares cuesta a lo sumo 2⁻⁷⁶,
  independientemente de su masa.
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

theorem limite_bajo (hm : 0<m) (hr : 2048≤r) :
    budget (2^bits) (tope-r) m ≤ 1/2^76 := by
  have h : (↑(tope-r):ℝ) ≤ 412806 := by exact_mod_cast (show tope-r ≤ 412806 by omega)
  have h1 : 0.0285*(↑(tope-r):ℝ) - bits*log 2 ≤ -76*log 2 := by
    push_cast
    linarith only [h,log_two_gt_d9]
  have h2 := mul_le_mul_of_nonneg_right h1 hm.le
  have h3 := budget_stop (X:=2^76) (j:=0) (by positivity) hm
  rw [budget,Nat.cast_zero,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) hm.ne',
    log_pow] at h3
  rw [budget,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) hm.ne',log_pow]
  push_cast at h3 h2 ⊢
  linarith only [h2,h3]

def Bueno (u B : ℕ) (f : Ficha) :=
  Protegido B f.2.2 f.1 ∧ (f.2.2 ≤ 2^10000*B →
    Banda u f.2.2 f.1 f.2.1 (2^10020))

theorem bueno (h : Nodo u tope H x r e v m A) (p : Salvo r e A)
    (hh : Espacio u B) (ht : Protegido B x r) : Bueno u B (r,e,x) := by
  refine ⟨ht,?_⟩
  change x≤2^10000*B → _
  intro hx
  have he : A ≤ 2^10000 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<(2:ℝ)*B+1)
    exact (margen_fisico h p hh).trans (by exact_mod_cast hx.trans (Nat.mul_le_mul_left _ (by omega : B≤2*B+1)))
  apply h.tramo.banda
  have hr : (r:ℝ)+1 ≤ 2^20 := by
    exact_mod_cast (Nat.succ_le_succ h.cupo).trans (by decide : tope+1≤2^20)
  rw [Nat.cast_pow,Nat.cast_ofNat,show 10020=20+10000 by decide,pow_add]
  exact mul_le_mul hr he (zero_le_one.trans h.masa.grande) (by positivity)

def Doble (u B x r e : ℕ) (m : ℝ) :=
  ∃ I J : Finset Ficha, Lote u (2^19000) tope x e I ∧
    Lote u (tope+1) tope x e J ∧ (∀ f∈I, Bueno u B f) ∧
    budget (2^bits) (tope-r) m ≤ I.card*precio tope bits + J.card*(1/2^76)

theorem bueno_final (pp : Plan tope bits H 19000)
    (h : Nodo u tope H x r e v m A) (p : Salvo r e A)
    (hh : Espacio u B) (ht : Protegido B x r)
    (hc : tope-r=0 ∨ (2:ℝ)^bits*m≤1) : Doble u B x r e m := by
  refine ⟨_,∅,una h.cupo (h.final pp),by simp [Lote],?_,?_⟩
  · simpa only [mem_singleton,forall_eq] using bueno h p hh ht
  rw [card_singleton,card_empty,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,add_zero]
  exact parada h.masa.vivo (Nat.sub_le tope r) hc

theorem bajo_final (h : Nodo u tope H x r e v m A) (p : Baja r e) (ha : A=1) :
    Doble u B x r e m := by
  have he : Banda u x r e (tope+1) := h.tramo.banda (by
    rw [ha,mul_one]
    exact_mod_cast Nat.succ_le_succ h.cupo)
  refine ⟨∅,_,by simp [Lote],una h.cupo he,by simp,?_⟩
  rw [card_singleton,card_empty,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,zero_add]
  exact limite_bajo h.masa.vivo (coste_bajo h.tramo.camino p)

#print axioms limite_bajo
#print axioms bueno
#print axioms bueno_final
#print axioms bajo_final

end
end Ratón.Tronco
