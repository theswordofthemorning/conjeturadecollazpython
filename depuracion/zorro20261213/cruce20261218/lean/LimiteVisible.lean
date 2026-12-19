import LeyVisible

/-!
  En el caso periódico la media tiene un límite explícito
  en términos de la distribución de los fondos de la clase.
-/
namespace Futuro
open Finset Filter Topology CollatzLocal CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage Ceiling
open Raices IgualdadIdentitaria Ratón.Tronco
open scoped Classical
noncomputable section
variable {a b c d e i j k m n x y z B D H K M N T : ℕ}
variable {p q ε : ℝ} {F G : ℕ → Prop} {S U : Finset ℕ}
set_option exponentiation.threshold 1000000
open Longitud Power
variable {L : ℕ}
local notation "ℓ" => Ritmo.rango
variable {V : ℕ → ℕ}
variable {A R : ℕ → ℕ}

def media (x : ℕ) (s : Muestra) := (lectura x s.M s.b s.N:ℝ) / s.N

theorem aporta (x b : ℕ) (s : Muestra) :
    aporte x b s=(∑ i∈range s.N,
      if dato x (s.valor i)=b then (b:ℝ) else 0)/s.N := by
  rw [aporte,tasa,mide,proportion,←mul_div_assoc,←sum_filter,sum_const,nsmul_eq_mul,
    mul_comm (b:ℝ)]
  congr 4
  all_goals first | rfl | (unfold Muestra.valor;congr 1)

theorem finita_visible (h : ∀ i : ℕ,collatz^[i] x≤B) (s : Muestra) :
    ∑ b∈range (B+1),aporte x b s=media x s := by
  simp_rw [aporta]
  rw [←Finset.sum_div,sum_comm,media,lectura,Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hv : dato x (s.valor i) ∈ range (B+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (bajo_tope h _))
  rw [sum_eq_single_of_mem _ hv,ite_eq_left rfl]
  · rfl
  exact fun _ _ hne => ite_eq_right (Ne.symm hne)

theorem limite_visible (h : repite x) :
    Tendsto (media x) muestras (𝓝 (∑' b,momento (Identicos x) b)) := by
  obtain ⟨B,hB⟩ := tope h
  rw [tsum_eq_sum (s:=range (B+1)) (fun b hb => limite_peso hB hb)]
  have hv : Tendsto (fun s => ∑ b∈range (B+1),aporte x b s) muestras
      (𝓝 (∑ b∈range (B+1),momento (Identicos x) b)) := by
    apply tendsto_finsetSum (f:=aporte x)
    exact fun b _ => esperado x b
  exact hv.congr' (Eventually.of_forall (finita_visible hB))

theorem distinto (datos : Datos) (hx : 0<x) (h : ¬repite x) :
    Tendsto (media x) muestras atTop := by
  refine tendsto_atTop.mpr fun c => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt c
  filter_upwards [ilimitado datos hx h n,longitud] with s hs hp
  refine hn.le.trans ?_
  rw [media,le_div_iff₀ (by positivity)]
  exact_mod_cast hs.le

#print axioms finita_visible
#print axioms limite_visible
#print axioms distinto
end
end Futuro
