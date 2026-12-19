import LimiteLargo

/-!
  Si F es estable por T desde una altura fija, su densidad vale a la vez
  en todas las progresiones de tamaño subpotencial, incluso en la peor.
-/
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
variable {L M : ℕ} {ρ ε π : ℝ}

theorem altura (hj : j≤d) (hd : 0<d) :
    M*2^j ≤ 2^((ℓ M+2)*d) := by
  have h : ℓ M+1+j ≤ (ℓ M+2)*d := by
    have hv := Nat.le_mul_of_pos_right (ℓ M+1) hd
    rw [show ℓ M+2=ℓ M+1+1 by omega,Nat.add_mul,one_mul]
    omega
  exact (Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide : 1<2) M).le).trans
    (by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) h)

theorem transferencia (hf : After M F) : Pasa (ℓ M+2) F F := by
  intro u z h
  obtain ⟨d,h1,h2,_,_,j,hj,k,hk,e⟩ := h
  rcases Nat.eq_zero_or_pos d with hd|hd
  · rw [show j=0 by omega,show k=0 by omega,iterar,iterar] at e
    rw [e];exact id
  rw [←Franja.alto hf ((altura hj hd).trans h1),
    ←Franja.alto hf ((altura hk hd).trans h2),e]
  exact id

theorem progresiones (hf : After M F) (hp : Ceiling.CommonDensity F π) : Todas F π := by
  intro ε he
  obtain ⟨L,hg⟩ := existe (ℓ M+2) (show 0<ε/4 by positivity)
  have hn : After M (fun x => ¬F x) := fun x hx => not_congr (hf x hx)
  refine ⟨L,by have := hg.1;omega,?_⟩
  have hl := inferior (transferencia hf) (by omega) hg he (Seleccion.habitual hp)
  have hu := inferior (transferencia hn) (by omega) hg he (Seleccion.habitual (negativa hp))
  filter_upwards [hl,hu,eventually_gt_atTop (0:ℕ)] with N h1 h2 hN
  intro m b hm hM hb
  specialize h1 m b hm hM hb
  specialize h2 m b hm hM hb
  unfold mide at *
  rw [Seleccion.complemento (fun i => F (m*i+b)) hN] at h2
  rw [abs_lt]
  constructor <;> linarith only [h1,h2]

def Subpotencia (A B : ℕ → ℕ) := ∀ L : ℕ, 0<L →
  ∀ᶠ N in atTop, 0<A N ∧ A N≤2^bits L N ∧ B N≤2^bits L N

theorem Todas.limite {A B : ℕ → ℕ} (h : Todas F π) (hs : Subpotencia A B) :
    Tendsto (fun N => mide F N (A N) (B N)) atTop (𝓝 π) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨L,hL,hg⟩ := h ε he
  filter_upwards [hg,hs L hL] with N hn hp
  rw [Real.dist_eq]
  exact hn _ _ hp.1 hp.2.1 hp.2.2

theorem por_clase (hf : Estable F) (hp : Ceiling.CommonDensity F π) : Todas F π :=
  progresiones (M:=0) (fun x _ => ⟨hf _ _ (un_paso x).simetria,hf _ _ (un_paso x)⟩) hp

end
#print axioms altura
#print axioms transferencia
#print axioms progresiones
#print axioms Todas.limite
#print axioms por_clase
end Longitud
