import VentanaLista
import DosCrecientes

/-! Una banda de plazos por vez. El prefijo consume la primera mitad
  del menor plazo. Se descuentan los estados múltiples y la masa. -/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}
variable {b J e h : ℕ}

def mitad (h : ℕ) := (2:ℕ)^(10000*h-1)
def radio (h : ℕ) : ℕ := 2^(2499*h)

theorem dos_mitades (hh : 1≤h) : lado h = 2*mitad h := by
  rw [lado,mitad,←pow_succ',Nat.sub_add_cancel (by omega)]

theorem cabe_holgura (hh : 1≤h) : 512*2^h ≤ mitad h := by
  rw [show 512=2^9 by decide,←pow_add,mitad]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem caben (hh : 1≤h) : Altas (lado h) (mitad h) (abanico (2^h)) 0 := by
  refine ⟨by simp [Valid,v],fun p hp => ?_⟩
  have h1 := (miembro.mp hp).1
  have h2 := cabe_holgura hh
  have h3 := dos_mitades hh
  have h4 : 0 < 2^h := by positivity
  omega

theorem pocas (hh : 1≤h) : (2:ℝ)^(4999*h)*mu 1 (abanico (2^h)) (mitad h) ≤ 2*L := by
  have ha := superior_una (Nat.one_le_pow h 2 (by decide)) (mitad h)
  have ht : (2:ℝ)^(10000*h) = 2*(mitad h:ℝ) := by exact_mod_cast dos_mitades hh
  have hs : (2:ℝ)^(5000*h) ≤ 2*Real.sqrt (mitad h) := by
    have hu : ((2:ℝ)^(5000*h))^2 ≤ (2*Real.sqrt (mitad h))^2 := by
      rw [←pow_mul,show 5000*h*2=10000*h by omega,ht,mul_pow,
        Real.sq_sqrt (by positivity)]
      linarith only [Nat.cast_nonneg (α:=ℝ) (mitad h)]
    exact le_of_sq_le_sq hu (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0<(2:ℝ)^h)
  rw [←mul_assoc,←pow_add,show h+4999*h=5000*h by omega]
  push_cast at ha
  exact (mul_le_mul_of_nonneg_right hs (mu_pos ..)).trans (by linarith only [ha])

set_option exponentiation.threshold 1024 in
theorem apaga (hh : 1≤h) : (2:ℝ)^(8*2^h)*0.98^mitad h ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤0.98)
    (by norm_num) (cabe_holgura hh)) (by positivity : 0≤(2:ℝ)^(8*2^h))).trans ?_
  rw [pow_mul,pow_mul,←mul_pow]
  exact pow_le_one₀ (by positivity) (by norm_num)

theorem resabio (hh : 20≤h) :
    (2:ℝ)^(4999*h)*(0.98^mitad h*
      (mass (abanico (2^h)) 0 + 50*2^21*(lado h:ℝ))) ≤ 1+50*2^21 := by
  have hu := decae hh
  have ha : mass (abanico (2^h)) 0 ≤ (2:ℝ)^(4*2^h) := by
    refine (inicio_masa _).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hb : (lado h:ℝ) ≤ (2:ℝ)^(4*2^h) := by
    rw [lado,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hc : (2:ℝ)^(4999*h) ≤ 2^(4*2^h) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hm := masa_pos (abanico (2^h)) 0
  calc
    _ ≤ (2:ℝ)^(4*2^h)*(0.98^mitad h*(2^(4*2^h)+50*2^21*2^(4*2^h))) := by gcongr
    _ = 2^(8*2^h)*0.98^mitad h*(1+50*2^21) := by
      rw [show 8*2^h=4*2^h+4*2^h by omega,pow_add]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by norm_num) (apaga (by omega))

end
#print axioms caben
#print axioms pocas
#print axioms apaga
#print axioms resabio
end Listas
