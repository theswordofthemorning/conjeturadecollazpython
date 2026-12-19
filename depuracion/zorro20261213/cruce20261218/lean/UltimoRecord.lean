import Treinta
import Citas
import VentanasComunes

/-!
  El último récord inclinado ANTES de una ventana. Si el rango allí
  es grande, aún queda al menos la mitad de la lectura local. Si es
  pequeño se puede acotar la longitud de todo lo que queda por recorrer.
-/
namespace Baile.Ruta
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve Ritmo Auditoria Salidas
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y z h H : ℕ} {ε u v : ℝ} {S : Finset ℕ}

def Antes (m x j : ℕ) := ∀ i, i < j → 2^m ≤ advance x i

theorem cola (hf : Despejado m x) (ht : Recordar x t) :
    Despejado m (advance x t) := by
  intro i hi
  rw [←Slide.add]
  exact hf _ (Record.extend ht hi)

theorem Antes.sigue (ha : Antes m x j) (t : ℕ) :
    Antes m (advance x t) (j-t) := by
  intro i hi
  rw [←Slide.add]
  exact ha _ (by omega)

theorem grande (hm : 14≤m) : 15000≤2^m :=
  le_trans (by decide : 15000 ≤ 2^14) (Nat.pow_le_pow_right (by decide) hm)

theorem ultimo (x a : ℕ) : ∃ t, t ≤ a ∧ Recordar x t ∧
    ∀ i, i ≤ a → Recordar x i → i ≤ t := by
  let A := (range (a+1)).filter (Recordar x)
  have he (i : ℕ) : i∈A ↔ i ≤ a ∧ Recordar x i := by simp [A]
  have ha : A.Nonempty := ⟨0,(he 0).mpr ⟨by omega,low_zero _ _ _⟩⟩
  have hh := (he _).mp (max'_mem A ha)
  exact ⟨_,hh.1,hh.2,fun i hi ht => le_max' A _ ((he _).mpr ⟨hi,ht⟩)⟩

theorem tiempo (hm : 14≤m) (hg : Despejado m x) (ha : Antes m x j) :
    j≤14900*(rango x+1)+rango x+14 := by
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · omega
  obtain ⟨t,ht,hz,hu⟩ := ultimo x (j-1)
  have ht' := ha t (by omega)
  have h1 := (grande hm).trans ht'
  have h2 : t≤14900*(rango x+1) := hasta
    (Nat.lt_pow_succ_log_self (by decide : 1<2) x) (by omega) hz
  have h3 : rango (advance x t) < rango x+1+13 := by
    have hr := proyeccion hz
    have hn : x<2^(rango x+1) := Nat.lt_pow_succ_log_self (by decide) x
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_add]
    omega
  obtain ⟨d,hd,hd',he⟩ := rebasa (hg t hz ht')
  have hl : j≤t+d := by
    by_contra! h
    have := hu _ (show t+d≤j-1 by omega) (Record.extend hz he)
    omega
  omega

theorem antes_mitad (ho : 65536*(h+1) ≤ rango x) (hf : Fine h 0 (rango x) x) :
    ∃ d, 0<d ∧ 2*d≤rango x ∧ Recordar x d := by
  let j := rango x/2
  obtain ⟨d,hd,hl,hc⟩ := corte x j
  have hj : 2*j≤rango x ∧ rango x≤2*j+1 := by unfold j;omega
  refine ⟨d,?_,by omega,hl⟩
  by_contra! h
  have ht := abs_le.mp (hf j (by omega))
  unfold offset at ht
  have he := pequeno ho
  have hw : 64*oddCount x j ≤ 32*j+rango x := by
    exact_mod_cast (show 64*(oddCount x j:ℝ)≤32*j+(rango x:ℝ) by linarith only [ht,he])
  omega

theorem margen_inicial (hf : Limpio h x) (ht : Recordar x t) (ha : t ≤ a)
    (hz : 10000≤advance x t) (ho : 65536*(h+1)≤rango (advance x t))
    (hu : ∀ i, i ≤ a → Recordar x i → i ≤ t) :
    2*(a-t)<rango (advance x t) := by
  obtain ⟨d,hd,hd',he⟩ := antes_mitad ho (hf t ht hz)
  by_contra! hh
  have := hu _ (by omega : t+d≤a) (Record.extend ht he)
  omega

#print axioms cola
#print axioms Antes.sigue
#print axioms grande
#print axioms ultimo
#print axioms tiempo
#print axioms antes_mitad
#print axioms margen_inicial
end
end Baile.Ruta
