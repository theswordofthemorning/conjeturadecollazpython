import MitadLista

/-! En el bloque de escala h se excluyen todas las parejas distintas
  de diferencia ≤2^(2499 h), con coste geométrico en h. -/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}
variable {b J e h : ℕ}

def fijoRadio := 208*(centro+8100)
def totalRadio := lote+fijoRadio*(202*L+(1+50*2^21))

theorem fijo_pos_radio : 0 < fijoRadio := by
  have := centro_pos
  unfold fijoRadio
  positivity

theorem radio_pos : 0 < totalRadio := by
  have := lote_pos
  have := fijo_pos_radio
  have hu : 0 < L := lt_of_lt_of_le (by norm_num) Lgrande
  unfold totalRadio
  positivity

theorem precio_radio (h : ℕ) :
    (2:ℝ)^h*porVisita (radio h) ≤ fijoRadio*2^(4999*h) := by
  have hc := centro_pos
  have ha : (1:ℝ)+2^(2499*h) ≤ 2*2^(2499*h) := by
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=2499*h)]
  rw [porVisita,radio,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ (2:ℝ)^h*(52*(2*2^(2499*h))^2*(centro+8100)) := by gcongr
    _ = _ := by
      rw [fijoRadio,show 4999*h=h+2499*h*2 by omega,pow_add,pow_mul (2:ℝ) (2499*h)]
      ring

theorem muchas (hh : 20≤h) (hj : J≤lado (h+1)) :
    (2:ℝ)^h*(J*mu 2 (abanico (2^h)) (mitad h)) ≤ lote := by
  have hu := temprana hh (dos_mitades (by omega : 1≤h)).le
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (Nat.cast_le.mpr hj) hu (mu_pos ..) (Nat.cast_nonneg _))
      (by positivity : 0≤(2:ℝ)^h)).trans_eq ?_
  rw [lado,Nat.cast_pow,Nat.cast_ofNat,Nat.mul_succ,pow_add,lote]
  generalize (2:ℝ)^10000 = v
  field_simp

theorem cubre_ventana (hh : 20≤h) (hj : J≤lado (h+1)) :
    ventana (radio h) J (abanico (2^h)) (lado h) ≤ totalRadio*(1/2)^h := by
  rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity),mul_comm]
  have hl : 1≤h := by omega
  rw [dos_mitades hl,two_mul]
  refine (mul_le_mul_of_nonneg_left (con_tres _ _ _ (caben hl))
    (by positivity : 0≤(2:ℝ)^h)).trans ?_
  rw [mul_add,totalRadio]
  refine add_le_add (muchas hh hj) ?_
  rw [←mul_assoc]
  have hp := mu_pos 1 (abanico (2^h)) (mitad h)
  have hm := masa_pos (abanico (2^h)) 0
  refine (mul_le_mul_of_nonneg_right (precio_radio h) (add_nonneg
    (mul_nonneg (by norm_num) hp) (mul_nonneg (pow_nonneg (by norm_num) _)
      (add_nonneg hm (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [pocas hl,resabio hh]) fijo_pos_radio.le

def frontera (k : ℕ) := radio (escala k)

theorem suma_ventana (hh : 20≤h) :
    ∑ k ∈ Ico (lado h) (lado (h+1)), prob (frontera k) (formas k) k ≤
      totalRadio*(1/2)^h := by
  have he (k : ℕ) (hk : k ∈ Ico (lado h) (lado (h+1))) :
      prob (frontera k) (formas k) k = prob (radio h) (abanico (2^h)) k := by
    rw [frontera,formas,tam,identifica hk]
  rw [sum_congr rfl he,sum_Ico_eq_sum_range]
  exact cubre_ventana hh (Nat.sub_le ..)

theorem serie_radio : Summable (fun k => prob (frontera k) (formas k) k) := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num)).mul_left totalRadio
  exact por_bandas lado_crece lado_largo (fun _ => prob_pos ..)
    (fun _ => mul_nonneg radio_pos.le (by positivity)) hs (m:=20) (fun _ h => suma_ventana h)

end
#print axioms precio_radio
#print axioms muchas
#print axioms cubre_ventana
#print axioms suma_ventana
#print axioms serie_radio
end Listas
