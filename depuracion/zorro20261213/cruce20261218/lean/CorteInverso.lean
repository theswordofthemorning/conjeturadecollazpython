import HojaFisica

/-!
  El árbol inverso se corta al consumir el presupuesto de pasos impares
  o al bajar la masa hasta 2^(-K). La comparación de entropía que paga
  los pasos impares es budget_split de Level.Count.Tree.TreeEntropy.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 30000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}

structure Plan (D K H L : ℕ) : Prop where
  orden : (K+27)*1250 ≤ H*1127
  margen : (D+1)*4*2^H ≤ 2^L

structure Nodo (u D H x r e : ℕ) (v : ℕ → ℕ) (m A : ℝ) : Prop where
  tramo : Posicion u x r e A
  masa : Carga v x m A
  cota : A ≤ 4*2^H
  cupo : r ≤ D

theorem Nodo.final (p : Plan D K H L) (h : Nodo u D H x r e v m A) :
    Banda u x r e (2^L) := by
  apply h.tramo.banda
  have hl : ((D:ℝ)+1)*4*2^H ≤ 2^L := by exact_mod_cast p.margen
  rw [Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ ((D:ℝ)+1)*(4*2^H) := by
      have := h.cupo
      have := h.masa.grande
      have := h.cota
      gcongr
    _ ≤ _ := by rwa [← mul_assoc]

theorem Nodo.sigue (p : Plan D K H L) (hv : Etiquetas v)
    (h : Nodo u D H x r e v m A) (hm : 1≤(2:ℝ)^K*m) (hj : r+j≤D)
    (hr : Rama x y j k) (hy : y%3=2) (hc : Carga v y w (avanza j k A)) :
    Nodo u D H y (r+j) (e+k) v w (avanza j k A) :=
  ⟨h.tramo.avance hr hy,hc,(limite h.masa.grande hr.corto).trans
    (mul_le_mul_of_nonneg_left (acotada hv h.masa hm p.orden) (by norm_num)),hj⟩

def precio (D K : ℕ) : ℝ := (1+0.0285*D)/((2:ℝ)^K)

theorem parada (hm : 0<m) (hj : j≤D) (ht : j=0 ∨ (2:ℝ)^K*m≤1) :
    budget (2^K) j m ≤ precio D K := by
  refine (budget_stop (by positivity) hm).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,precio]
  rcases ht with he|he
  · rw [he,Nat.cast_zero,mul_zero,zero_mul,zero_add]
    exact div_le_div_of_nonneg_right (by simp;positivity) (by positivity)
  apply (le_div_iff₀ (by positivity)).mpr
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  have hu := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) j)
  linarith only [hu,Nat.cast_le (α:=ℝ) |>.mpr hj]

def Cortado (u D K L x r e : ℕ) (m : ℝ) :=
  ∃ S, Lote u (2^L) D x e S ∧ budget (2^K) (D-r) m ≤ S.card*precio D K

theorem terminal (p : Plan D K H L) (h : Nodo u D H x r e v m A)
    (hp : D-r=0 ∨ (2:ℝ)^K*m≤1) : Cortado u D K L x r e m := by
  refine ⟨_,una h.cupo (h.final p),?_⟩
  rw [card_singleton,Nat.cast_one,one_mul]
  exact parada h.masa.vivo (Nat.sub_le D r) hp

theorem agrega (hr : r<D) (hm : 0<m) (hq : 1/220 ≤ q) (hq' : q<1)
    (ha : Rama x (4*x) 0 2) (hb : Rama x y 1 k)
    (hs : Cortado u D K L (4*x) r (e+2) (m*q))
    (ht : Cortado u D K L y (r+1) (e+k) (m*(1-q))) : Cortado u D K L x r e m := by
  obtain ⟨S,hl,hs⟩ := hs
  obtain ⟨U,hv,ht⟩ := ht
  obtain ⟨h,hd⟩ := hl.junta hv ha hb
  refine ⟨_,h,?_⟩
  have h0 := budget_split (X:=2^K) (j:=D-(r+1)) (by positivity) hm hq hq'
  rw [show D-(r+1)+1=D-r by omega] at h0
  rw [card_union_of_disjoint hd,Nat.cast_add,add_mul]
  exact h0.trans (add_le_add hs ht)

#print axioms Nodo.sigue
#print axioms terminal
#print axioms agrega
end
end Ratón.Tronco
