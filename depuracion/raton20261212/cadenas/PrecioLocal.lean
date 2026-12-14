/- Palabra c de etiquetas. 0 permite cualquier paso y h>0 sigue a
   distancia h sin reunión. Se cuenta el corte entre i e i+1, incluso
   al final si la etiqueta en n cambia. -/
import FilaHueco
namespace Camaleonas.Huecos
open Salidas Intervalos Real Finset
variable {n x b h r t : ℕ} {c : ℕ → ℕ}

noncomputable def beta := Real.log 3/Real.log 2-1

theorem beta_pos : 0<beta := by
  unfold beta
  have hh : Real.log 2<Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  exact sub_pos.mpr ((one_lt_div (Real.log_pos (by norm_num))).mpr hh)

theorem beta_uno : beta≤1 := by
  unfold beta
  have hh : Real.log 3≤Real.log (2^2) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hh
  norm_num at hh
  have hp : Real.log 3/Real.log 2 ≤ 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num))).mpr hh
  linarith

def Admisible (x n h : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ i<n, c i≤h ∧ (c i≠0 → ¬Malo x (c i) i)

def cambio (c : ℕ → ℕ) (i : ℕ) : ℕ := if c i=c (i+1) then 0 else 1
def cortes (n : ℕ) (c : ℕ → ℕ) : ℕ := ∑ i ∈ range n, cambio c i
def trasladar (c : ℕ → ℕ) (t i : ℕ) := c (t+i)

noncomputable def pago (x : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℝ :=
  if c i=0 then -beta * ((iterar i x % 2 : ℕ):ℝ) else 1

def PorBloque (r C : ℕ) (ε : ℝ) : Prop :=
  ∀ {n x b h : ℕ} {c : ℕ → ℕ},
    0<x → x<2^b → 0<h → Admisible x n h c → cortes n c≤r →
    (∑ i ∈ range n, pago x c i)≤(b:ℝ)+ε*n+C*h

/-- Se justifica por escrito con formas Z₁,Z₂−Z₁,... y las dos
    valoraciones. La constante no depende de la palabra ni del ancho h. -/
def PrecioFijo : Prop :=
  ∀ r : ℕ, ∀ ε : ℝ, 0<ε → ∃ C : ℕ, PorBloque r C ε

theorem adelantar (ha : Admisible x n h c) (ht : t≤n) :
    Admisible (iterar t x) (n-t) h (trasladar c t) := by
  intro i hi
  obtain ⟨hu,hv⟩ := ha (t+i) (by omega)
  refine ⟨hu,fun he => ?_⟩
  unfold Malo Subespacios.Distinta at *
  unfold trasladar at *
  rw [←sumar t (c (t+i)),add_comm t (c (t+i)),sumar (c (t+i)) t,
    ←sumar t i,←sumar t i]
  exact hv he

theorem pago_traslado (x : ℕ) (c : ℕ → ℕ) (t i : ℕ) :
    pago (iterar t x) (trasladar c t) i=pago x c (t+i) := by
  unfold pago trasladar
  rw [sumar]

theorem cortes_suma (i j : ℕ) (c : ℕ → ℕ) :
    cortes (i+j) c=cortes i c+cortes j (trasladar c i) := by
  rw [cortes,cortes,cortes,sum_range_add]
  congr 1

theorem cortes_mono (ht : t≤n) (c : ℕ → ℕ) : cortes t c≤cortes n c := by
  have hh := cortes_suma t (n-t) c
  rw [Nat.add_sub_of_le ht] at hh; omega

theorem partir (hr : r≤cortes n c) : ∃ t≤n, cortes t c=r := by
  induction n with
  | zero =>
    have : cortes 0 c=0 := by simp [cortes]
    exact ⟨0,le_rfl,by omega⟩
  | succ n ih =>
    by_cases hl : r≤cortes n c
    · obtain ⟨i,hi,hc⟩ := ih hl
      exact ⟨i,by omega,hc⟩
    have he : cortes (n+1) c=cortes n c+cambio c n := sum_range_succ _ _
    have ht : cambio c n≤1 := by unfold cambio; split <;> omega
    exact ⟨n+1,le_rfl,by omega⟩

#print PrecioFijo
#print axioms beta_pos
#print axioms beta_uno
#print axioms adelantar
#print axioms partir
end Camaleonas.Huecos
