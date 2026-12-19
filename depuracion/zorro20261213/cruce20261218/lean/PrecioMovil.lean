import BloqueMovil

/-! Cota uniforme finita, con costes del borde, el arranque y el desacuerdo. -/
namespace Seleccion
open Finset Filter Topology CollatzLocal CollatzLocal.Power CollatzLocal.Narrow.TailDensity
open CollatzLocal.Descent Auditoria Auditoria.Arbol TresPistas
open scoped Classical
noncomputable section
local notation "ℓ" => Ritmo.rango
variable {M N k C x y a b d : ℕ} {U V F : ℕ → Prop} {p : ℝ} {r : ℕ → ℕ}

theorem suma_compara (h : Salta C U V) (hr : ∀ i, r i<M) (k N : ℕ) :
    acum (luz U) (M*N) ≤ M*(acum (luz (muestra M r V)) N + 1) +
      ((M:ℝ)+2^(C*k)) + ∑ x ∈ range (M*N), falla M k x := by
  let g x := luz U x - luz (fun i => i<M+2^(C*k)) x - falla M k x
  have ha : ∑ x ∈ range (M*N), g x ≤ M*(acum (luz (muestra M r V)) N + 1) := by
    rw [por_bloques]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (adelante _ N) (Nat.cast_nonneg (α:=ℝ) M))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    let y := M*(i+1)+r (i+1)
    have hs (j : ℕ) (hj : j∈range M) : g (M*i+j) ≤ luz V y := by
      have h1 := mem_range.mp hj
      have h2 := hr (i+1)
      have t : y=M*i+M+r (i+1) := by rw [←Nat.mul_succ]
      have hi := compara (k:=k) (M:=M) h (show M*i+j ≤ y by omega) (by omega)
      dsimp only [g]
      linarith only [hi]
    refine (sum_le_sum hs).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    rfl
  have hu : ∑ i ∈ range (M*N), luz (fun i => i<M+2^(C*k)) i ≤ (M:ℝ)+2^(C*k) := by
    exact (CapasAltas.umbral _ _).trans_eq (by push_cast; rfl)
  dsimp only [g] at ha
  rw [sum_sub_distrib,sum_sub_distrib] at ha
  unfold acum at *
  linarith only [hu,ha]

def coste (C M N k : ℕ) : ℝ :=
  2/(N:ℝ) + 1/(2:ℝ)^(C*k) + 2*Listas.mu 1 (Listas.abanico (bits M)) k

theorem tasa (U : ℕ → Prop) (N : ℕ) : proportion U N = acum (luz U) N / N := by
  simp only [proportion,acum,luz,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem tarifa (h : Salta C U V) (hr : ∀ i, r i<M) (hc : 1≤C)
    (hn : 2^(2*(C*k)) ≤ N) :
    proportion U (M*N) ≤ proportion (muestra M r V) N + coste C M N k := by
  have hm : 0<M := (Nat.zero_le _).trans_lt (hr 0)
  have hp : 0<N := lt_of_lt_of_le (by positivity) hn
  have ha : 2^k ≤ M*N := (Nat.pow_le_pow_right (by decide : 0<2)
    ((Nat.le_mul_of_pos_left k hc).trans (Nat.le_mul_of_pos_left _ (by decide : 0<2)))).trans
      (hn.trans (Nat.le_mul_of_pos_left _ hm))
  have hh := (suma_compara h hr k N).trans (add_le_add le_rfl (fallas _ _ ha))
  have hv : (2:ℝ)^(C*k) ≤ ((M*N:ℕ):ℝ)/(2:ℝ)^(C*k) := by
    rw [le_div_iff₀ (by positivity),←pow_add,←two_mul]
    exact_mod_cast hn.trans (Nat.le_mul_of_pos_left N hm)
  rw [tasa,tasa,coste,div_le_iff₀ (by positivity)]
  have hs : (M:ℝ) * N ≠ 0 := by positivity
  rw [Nat.cast_mul] at hh hv ⊢
  rw [add_mul,add_mul,add_mul,div_mul_eq_mul_div,show
    acum (luz (muestra M r V)) N * (M * (N:ℝ)) / N =
    M * acum (luz (muestra M r V)) N by field_simp]
  rw [show 2/(N:ℝ)*(M*N)=2*M by field_simp,one_div_mul_eq_div]
  linarith only [hh,hv]

end
#print axioms suma_compara
#print axioms tasa
#print axioms tarifa
end Seleccion
