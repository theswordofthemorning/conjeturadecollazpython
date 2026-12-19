import ExponenteExplicito

/-!
  La premisa es sobre el prefijo completo y se exige para todo X≥N.
  El resultado retiene la mitad de su piso y controla todos los pasos.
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
variable {H X T D : ℕ}

def cantidadAP (F : ℕ → Prop) (N M b : ℕ) := #{i ∈ range N | F (M*i+b)}
def Hasta (C H N M b : ℕ) :=
  0<N ∧ 0<M ∧ ∃ n : ℕ, 1≤n ∧ M≤2^n ∧ b≤2^n ∧ grado C H*n≤ℓ N

theorem resta {A B E : ℝ} (h1 : A ≤ B+E) (h2 : 1≤(H:ℝ)*A) (h3 : 2*(H:ℝ)*E≤1) :
    1 ≤ 2*(H:ℝ)*B := by
  linarith only [h2,h3,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) H)]

theorem efectivo (h : Pasa C U V) (hc : 1≤C) (hH : 1≤H) (hs : Hasta C H N M b)
    (hu : ∀ X≥N, X ≤ H * #{i ∈ range X | U i}) :
    N ≤ 2*H*cantidadAP V N M b := by
  obtain ⟨hN,hM,n,hn,h1,hb,ht⟩ := hs
  have he : 2^(2*(C*plazo n (radio H n))) ≤ N :=
    (Nat.pow_le_pow_right (by decide) ((posible hn hH C).trans ht)).trans
      (Nat.pow_log_le_self 2 hN.ne')
  obtain ⟨X,hX,huv⟩ := progresion h hc hn (radio_pos hH n) he hM h1 hb
  have hp : 1 ≤ H * proportion U X := by
    rw [proportion,←mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr (hN.trans_le hX)),one_mul]
    exact_mod_cast hu X hX
  have hv := resta huv hp (arancel hc hH n)
  rw [mide,proportion,←mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr hN),one_mul] at hv
  exact_mod_cast hv

theorem grado_pos (hc : 1≤C) (hH : 1≤H) : 0<grado C H := by
  have hv : 0<factor := lt_of_lt_of_le (by decide) cuatro
  exact Nat.mul_pos (Nat.mul_pos (by decide) hc) (pow_pos (Nat.mul_pos hv hH) _)

theorem hasta_potencia (hM : 0<M)
    (h : (2*max M b)^grado C H ≤ N) : Hasta C H N M b := by
  let t := max M b
  have ht : 0<t := hM.trans_le (le_max_left M b)
  let n := ℓ t+1
  have h0 : t < 2^n := Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have hu : 2^n ≤ 2*t := by
    unfold n
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 ht.ne')
  have ha : 2^(grado C H*n) ≤ N := by
    rw [Nat.mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left hu _).trans h
  exact ⟨lt_of_lt_of_le (Nat.two_pow_pos _) ha,hM,n,Nat.succ_pos _,
    (le_max_left M b).trans h0.le,(le_max_right M b).trans h0.le,
    Nat.le_log_of_pow_le (by decide) ha⟩

end
#print axioms efectivo
#print axioms grado_pos
#print axioms hasta_potencia
end Longitud
