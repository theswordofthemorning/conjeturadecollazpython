import TechoLargo

/-!
  Versión efectiva. De un testigo de masa 1/H en todos los intervalos
  grandes se obtiene masa 1/(2H) en toda progresión suficientemente larga.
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

def factor : ℕ := 2048*2^5200
def radio (H n : ℕ) := factor*H*(Nat.sqrt n+1)
def grado (C H : ℕ) := 10*C*(factor*H)^2

theorem grande : 8*K ≤ (factor:ℝ) := by
  unfold factor K Listas.B
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem cuatro : 260 ≤ factor := by
  exact le_trans (by decide : 260≤2048)
    (Nat.le_mul_of_pos_right _ (by positivity : 0<2^5200))

theorem radio_alto (H n : ℕ) : 4*H ≤ radio H n := by
  have hf : 4≤factor := (by decide : 4≤260).trans cuatro
  exact (Nat.mul_le_mul_right H hf).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem radio_pos (hH : 1≤H) (n : ℕ) : 0<radio H n :=
  lt_of_lt_of_le (by omega) (radio_alto H n)

theorem radio_bajo (hn : 1≤n) (H : ℕ) : radio H n^2 ≤ 4*(factor*H)^2*n := by
  have hs : (Nat.sqrt n+1)^2 ≤ 4*n := by
    rw [sq]
    have := Nat.sqrt_le n
    have := Nat.sqrt_le' n
    nlinarith
  rw [radio,mul_pow]
  exact (Nat.mul_le_mul_left _ hs).trans_eq (by ring)

theorem posible (hn : 1≤n) (hH : 1≤H) (C : ℕ) :
    2*(C*plazo n (radio H n)) ≤ grado C H*n := by
  have ht : 260 ≤ (factor*H)^2 :=
    (cuatro.trans (Nat.le_mul_of_pos_right _ hH)).trans (Nat.le_self_pow (by decide) _)
  have hd : plazo n (radio H n) ≤ 5*(factor*H)^2*n := by
    unfold plazo letras
    linarith only [Nat.mul_le_mul_right n ht,radio_bajo hn H]
  unfold grado
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C hd)).trans_eq (by ring)

theorem arancel (hc : 1≤C) (hH : 1≤H) (n : ℕ) :
    2*(H:ℝ)*(1/2^(C*plazo n (radio H n))+2*K*Real.sqrt n/radio H n) ≤ 1 := by
  have hm := radio_pos hH n
  have hv : 4*H ≤ 2^(C*plazo n (radio H n)) := by
    refine (radio_alto H n).trans ?_
    refine le_trans ?_ Nat.lt_two_pow_self.le
    exact (Nat.le_self_pow (by decide : (2:ℕ)≠0) _).trans
      ((Nat.le_add_left _ (256*n)).trans ((Nat.le_add_right _ (4*n)).trans
        (Nat.le_mul_of_pos_left _ hc)))
  have hu : Real.sqrt n ≤ Nat.sqrt n + (1:ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Nat.cast_nonneg _) zero_le_one,?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have ha : 8*(H:ℝ)*K*Real.sqrt n ≤ radio H n := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_right grande (Nat.cast_nonneg (α:=ℝ) H))
      hu (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [radio,Nat.cast_mul,Nat.cast_mul,Nat.cast_succ]
    linarith only [h]
  have hv' : 4*(H:ℝ) ≤ 2^(C*plazo n (radio H n)) := by exact_mod_cast hv
  rw [mul_add,←mul_div_assoc,←mul_div_assoc]
  have h1 : 2*(H:ℝ)*1/2^(C*plazo n (radio H n)) ≤ 1/2 := by
    rw [div_le_div_iff₀ (pow_pos (by norm_num) _) (by norm_num)]
    linarith only [hv']
  have h2 : 2*(H:ℝ)*(2*K*Real.sqrt n)/radio H n ≤ 1/2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm) (by norm_num)]
    linarith only [ha]
  exact (add_le_add h1 h2).trans_eq (by norm_num)

end
#print axioms grande
#print axioms radio_bajo
#print axioms posible
#print axioms arancel
end Longitud
