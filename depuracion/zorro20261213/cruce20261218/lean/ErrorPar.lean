import PrecioPar

/-! Diferencia entre la proporción de referencia y la condicionada.
  El cálculo sigue siendo finito. -/
namespace Longitud
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open Salidas Reinicios
open scoped Classical
noncomputable section
variable {p q : Pt} {x P : ℝ} {n j a b w r k N m t : ℕ}
variable {C i d u z : ℕ} {U V F : ℕ → Prop}
open Auditoria Auditoria.Arbol Filter Topology
open CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open CollatzLocal.Power
local notation "ℓ" => Ritmo.rango

theorem Marco.precio (h : Marco n a j b w) (hf : Pasa C U V)
    (hc : 1≤C) (hm : 0<m) (hn : 2^(2*(C*plazo n m)) ≤ N) :
    proportion U (cantidad (tipo a j b) w*N) ≤
      proportion (fun i => V (origen a j b w i)) N +
        (1/2^(C*plazo n m)+2*K*Real.sqrt n/m) := by
  have hn1 : 2^letras n m ≤ N := by
    refine le_trans (Nat.pow_le_pow_right (by decide) ?_) hn
    exact (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _ hc).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  have hp := h.total hf hm hn1
  have hu : (2:ℝ)^(C*plazo n m) ≤ N/(2:ℝ)^(C*plazo n m) := by
    rw [le_div_iff₀ (by positivity),←pow_add,←two_mul]
    exact_mod_cast hn
  have hN : 0<N := lt_of_lt_of_le (by positivity) hn
  let s := cantidad (tipo a j b) w
  have hs : 0<s := Nat.mul_pos (by positivity) h.impar.pos
  rw [Seleccion.tasa,Seleccion.tasa]
  change acum (luz U) (s*N) / ((s*N:ℕ):ℝ) ≤ cuenta a j b w V N/N+_
  rw [Nat.cast_mul,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
  refine hp.trans ?_
  rw [show (cantidad (tipo a j b) w:ℝ) = s from rfl]
  have hz := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) m)
  calc
    _ ≤ (s:ℝ)*(m*cuenta a j b w V N + m*(N/(2:ℝ)^(C*plazo n m))+
        2*N*K*Real.sqrt n) := mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add le_rfl hz) le_rfl) (Nat.cast_nonneg s)
    _ = _ := by field_simp;ring

def corte (C N : ℕ) := ℓ N/(4*C)
def resto (C N : ℕ) := Nat.sqrt (corte C N)

theorem rango_resto (hu : 260*n ≤ corte C N) (hn : 1≤n) :
    0<resto C N ∧ 2^(2*(C*plazo n (resto C N))) ≤ N := by
  have he : 1≤corte C N := by omega
  have hN : 0<N := by
    by_contra! h
    simp [corte,Ritmo.rango,show N=0 by omega] at he
  have hs : resto C N^2 ≤ corte C N := Nat.sqrt_le' _
  refine ⟨Nat.le_sqrt.mpr he,?_⟩
  refine (Nat.pow_le_pow_right (by decide) ?_).trans (Nat.pow_log_le_self 2 hN.ne')
  have h : plazo n (resto C N) ≤ 2*corte C N := by unfold plazo letras;omega
  calc
    _ ≤ 2*(C*(2*corte C N)) := by gcongr
    _ = 4*C*corte C N := by ring
    _ ≤ _ := Nat.mul_div_le ..

theorem largo_resto (hc : 1≤C) (hm : 0<resto C N) :
    ℓ N ≤ 16*C*resto C N^2 := by
  have he : corte C N < (resto C N+1)^2 := Nat.lt_succ_sqrt' _
  have hh : corte C N+1 ≤ 4*resto C N^2 := by
    refine (Nat.succ_le_of_lt he).trans ?_
    rw [show 4=2^2 by decide,←mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have hl : ℓ N < 4*C*(corte C N+1) := Nat.lt_mul_div_succ _ (by omega)
  exact hl.le.trans ((Nat.mul_le_mul_left _ hh).trans_eq (by ring))

end
#print axioms Marco.precio
#print axioms rango_resto
#print axioms largo_resto
end Longitud
