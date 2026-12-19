import Concentracion
import PuenteFases

/-!
  Salidas.T y las mismas quince fases y paridades de CambiosFantasma.
  La divisibilidad mide exactamente el tiempo imitado. Se cuentan
  restos diferentes para no pagar dos veces los inicios coincidentes.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

open PuenteFases (F referencia)

def fases : Finset ℕ := {1,5,7,10,17,25,37,55,82,41,61,91,136,68,34}

theorem vueltas : #fases=15 ∧ ∀ g ∈ fases, F g ∈ fases := by decide +kernel

theorem cerrada {g : ℕ} (hg : g∈fases) (j : ℕ) : referencia j g ∈ fases := by
  induction j generalizing g with
  | zero => exact hg
  | succ j ih => exact ih (vueltas.2 g hg)

def Sigue : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | l+1, x, g => x%2=g%2 ∧ Sigue l (T x) (F g)

theorem sigue (d x g : ℕ) : Sigue d x g ↔ 2^d ∣ x+g := by
  induction d generalizing x g with
  | zero => simp [Sigue]
  | succ d ih =>
    rw [Sigue,ih,pow_succ']
    by_cases ha : x%2=g%2
    · have he : 2*(T x+F g) = 3^(x%2)*(x+g) := by
        unfold T F
        rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> simp [h,←ha] <;> omega
      have hc : (2*2^d).Coprime (3^(x%2)) := by
        rw [←pow_succ']
        exact ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
      rw [and_iff_right ha]
      constructor
      · intro h
        apply hc.dvd_of_dvd_mul_left
        rw [←he]
        exact Nat.mul_dvd_mul_left _ h
      intro h
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
      rw [he]
      exact dvd_mul_of_dvd_right h _
    have hu : ¬ 2*2^d ∣ x+g := by
      intro h
      have : 2 ∣ x+g := dvd_trans (dvd_mul_right ..) h
      omega
    simp [ha,hu]

def copia (d x : ℕ) := ∃ g∈fases, 2^d ∣ x+g

theorem repite (d n x : ℕ) : copia d (2^d*n+x) ↔ copia d x := by
  have hn : 2^d ∣ 2^d*n := dvd_mul_right ..
  simp only [copia,add_assoc,Nat.dvd_add_right hn]

def espejo (d g : ℕ) := (2^d-g%2^d)%2^d

theorem entero (d g : ℕ) : 2^d ∣ espejo d g + g := by
  unfold espejo
  have ht : g%2^d < 2^d := Nat.mod_lt _ (by positivity)
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod,Nat.add_mod,
    Nat.mod_add_mod,Nat.sub_add_cancel ht.le,Nat.mod_self]

theorem firmas (d : ℕ) : ({x ∈ range (2^d) | copia d x}) = fases.image (espejo d) := by
  apply Finset.ext
  intro x
  rw [mem_filter,mem_range,copia,mem_image]
  constructor
  · rintro ⟨hx,g,hg,he⟩
    have e : espejo d g+g ≡ x+g [MOD 2^d] :=
      (Nat.dvd_iff_mod_eq_zero.mp (entero d g)).trans (Nat.dvd_iff_mod_eq_zero.mp he).symm
    exact ⟨g,hg,(e.add_right_cancel' g).eq_of_lt_of_lt (Nat.mod_lt _ (by positivity)) hx⟩
  rintro ⟨g,hg,rfl⟩
  exact ⟨Nat.mod_lt _ (by positivity),g,hg,entero d g⟩

theorem seis (hd : 6≤d) : #{x ∈ range (2^d) | copia d x}=15 := by
  rw [firmas,←vueltas.1]
  apply card_image_of_injOn
  intro a ha b hb e
  have h : espejo d b+a ≡ espejo d b+b [MOD 2^d] := by
    rw [←e]
    exact (Nat.dvd_iff_mod_eq_zero.mp (entero d a)).trans
      (by rw [e]; exact (Nat.dvd_iff_mod_eq_zero.mp (entero d b)).symm)
  have he := (h.add_left_cancel' _).of_dvd (Nat.pow_dvd_pow 2 hd)
  have ht : ∀ r ∈ fases, ∀ t ∈ fases, r%64=t%64 → r=t := by decide +kernel
  exact ht a ha b hb he

#print axioms vueltas
#print axioms cerrada
#print axioms sigue
#print axioms repite
#print axioms entero
#print axioms firmas
#print axioms seis
end
end Baile
