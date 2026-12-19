import FechaPar

/-! Una llamada en la progresión condicionada por cada w·2^f de referencia.
  Sólo se descuenta la parte inicial y las parejas sin certificado. -/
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

theorem Marco.suma (h : Marco n a j b w) (hf : Pasa C U V)
    (hr : r < cantidad (tipo a j b) w) (hn : 2^letras n m ≤ N) :
    acum (fun i => luz U (compara (tipo a j b) w r i)) N ≤
    acum (fun i => luz V (origen a j b w i)) N + 2^(C*plazo n m)+
      2*N*survive (letras n m) (tipo a j b) (base (largo (tipo a j b)) r) := by
  let p := tipo a j b
  let q := base (largo p) r
  let H := 2^(C*plazo n m)
  have hu (i : ℕ) : luz U (compara p w r i) ≤
      luz V (origen a j b w i) + luz (fun i => i < H) i + error p q (letras n m) (w*i) := by
    have ha : H ≤ i → walk (letras n m) (w*i) p = walk (letras n m) (w*i) q →
        U (compara p w r i) → V (origen a j b w i) := fun hi he =>
      hf _ _ (h.alcanza hr hi he)
    unfold luz error
    split_ifs <;> norm_num1
    exfalso
    exact ‹¬ V _› (ha (by omega) (by assumption) (by assumption))
  have hs := sum_le_sum (s:=range N) (fun i _ => hu i)
  rw [sum_add_distrib,sum_add_distrib] at hs
  exact hs.trans (add_le_add (add_le_add le_rfl
    ((CapasAltas.umbral _ _).trans_eq (by unfold H;push_cast;rfl))) (bruto h.impar _ _ hn))

def cuenta (a j b w : ℕ) (V : ℕ → Prop) (N : ℕ) :=
  acum (fun i => luz V (origen a j b w i)) N


theorem lee (p : Pt) (w N : ℕ) (U : ℕ → Prop) :
    acum (luz U) (cantidad p w*N) =
      ∑ r ∈ range (cantidad p w), acum (fun i => luz U (compara p w r i)) N := by
  unfold acum
  rw [Seleccion.por_bloques,sum_comm]
  rfl

theorem Marco.total (h : Marco n a j b w) (hf : Pasa C U V)
    (hm : 0<m) (hn : 2^letras n m ≤ N) :
    m*acum (luz U) (cantidad (tipo a j b) w*N) ≤ (cantidad (tipo a j b) w:ℝ) *
      (m*cuenta a j b w V N + m*2^(C*plazo n m)+2*N*K*Real.sqrt n) := by
  let p := tipo a j b
  have he := toda hm h.h h.hw h.nivel h.inicio
  have hs := sum_le_sum (s:=range (cantidad p w)) fun _ hr => h.suma hf (mem_range.mp hr) hn
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum] at hs
  rw [lee]
  have hp := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) m)
  have hv := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) N)
  unfold p at hp
  unfold cuenta
  linarith only [hp,hv]

end
#print axioms Marco.suma
#print axioms lee
#print axioms Marco.total
end Longitud
