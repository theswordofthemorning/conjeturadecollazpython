/- Las diferencias de peso acotan la razón entre cualquiera de las
   tres fases. La tercera pareja resta parte del presupuesto total. -/
import TresFases
namespace Camaleonas
open Salidas TresUnos Real Finset

structure TresCorta (l x y z : ℕ) : Prop extends Tercios l x y z where
  cota : l<2^64
  piso : ∀ i, 2^71≤ iterar i x
  pocos : desacuerdos (3*l) x y≤236

variable {l x y z : ℕ}

theorem TresCorta.girar (h : TresCorta l x y z) (i : ℕ) (hi : i≤3*l) :
    TresCorta l (iterar i x) (iterar i y) (iterar i z) := by
  obtain ⟨hg,he⟩ := h.toTercios.girar i hi
  exact ⟨hg,h.cota,fun j => by rw [←sumar]; exact h.piso _,he.le.trans h.pocos⟩

theorem TresCorta.sigue (h : TresCorta l x y z) : TresCorta l y z x := by
  have hh := h.girar l (by omega)
  rwa [h.xy,h.yz,h.zx] at hh

theorem error_tercio (hl : l<2^64) (hm : ∀ i, 2^71≤ iterar i x) :
    0 ≤ ∑ i ∈ range l, errorImpar (iterar i x) ∧
    ∑ i ∈ range l, errorImpar (iterar i x) ≤ 1/2 := by
  have hx : 0<x := lt_of_lt_of_le (by decide : 0<2^71) (hm 0)
  refine ⟨sum_nonneg fun i _ => (signo_error (PasoGiro.iterado_positivo hx i)).1,?_⟩
  apply le_trans (b:=∑ _i ∈ range l, (1:ℝ)/(3*2^71))
  · apply sum_le_sum
    intro i _
    have hi : (2:ℝ)^71≤ iterar i x := by exact_mod_cast hm i
    exact (signo_error (PasoGiro.iterado_positivo hx i)).2.trans
      (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [sum_const,card_range,nsmul_eq_mul]
  have ht : (l:ℝ)<2^64 := by exact_mod_cast hl
  linarith

theorem pesos_tercio (l x y : ℕ) : peso l x ≤ peso l y + desacuerdos l x y := by
  have := ventaja_peso l x y
  unfold desacuerdos
  omega

set_option maxHeartbeats 700000 in
theorem TresCorta.razon (h : TresCorta l x y z) {b r : ℕ}
    (hab : b≤desacuerdos l x y) (hbc : b≤desacuerdos l y z)
    (hb : ((236-b:ℕ):ℝ)*log 3+1 < 3*(r:ℝ)*log 2) :
    y<2^r*x ∧ z<2^r*x := by
  have h0 : 0<x := lt_of_lt_of_le (by decide : 0<2^71) (h.piso 0)
  have h1 : 0<y := h.xy ▸ PasoGiro.iterado_positivo h0 l
  have h2 : 0<z := h.yz ▸ PasoGiro.iterado_positivo h1 l
  have hx := log_recorrido h0 l
  have hy := log_recorrido h1 l
  have hz := log_recorrido h2 l
  rw [h.xy] at hx
  rw [h.yz] at hy
  rw [h.zx] at hz
  unfold brechaCiclo at hx hy hz
  obtain ⟨ex,fx⟩ := error_tercio h.cota h.piso
  obtain ⟨ey,fy⟩ := error_tercio h.cota h.sigue.piso
  obtain ⟨ez,fz⟩ := error_tercio h.cota h.sigue.sigue.piso
  have hs := h.pocos
  rw [h.total] at hs
  have hxy := pesos_tercio l x y
  have hxz := pesos_tercio l x z
  have hyz := pesos_tercio l y z
  rw [show desacuerdos l x z=desacuerdos l z x by unfold desacuerdos; omega] at hxz
  have h3 := (Real.log_pos (by norm_num : (1:ℝ)<3)).le
  constructor
  · have hw : 2*peso l x ≤ peso l y + peso l z + (236-b) := by omega
    have hv : 2*(peso l x:ℝ) ≤ peso l y + peso l z + ((236-b:ℕ):ℝ) := by exact_mod_cast hw
    have he := mul_le_mul_of_nonneg_right hv h3
    have ht : (y:ℝ)<2^r*x := by
      rw [←Real.log_lt_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_pow]
      linarith
    exact_mod_cast ht
  · have hw : peso l x+peso l y ≤ 2*peso l z + (236-b) := by omega
    have hv : (peso l x:ℝ)+peso l y ≤ 2*peso l z + ((236-b:ℕ):ℝ) := by exact_mod_cast hw
    have he := mul_le_mul_of_nonneg_right hv h3
    have ht : (z:ℝ)<2^r*x := by
      rw [←Real.log_lt_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_pow]
      linarith
    exact_mod_cast ht

theorem TresCorta.caben (h : TresCorta l x y z) (hx : x<2^130 ∨ y<2^130 ∨ z<2^130) :
    x<2^258 ∧ y<2^258 ∧ z<2^258 := by
  have hb : ((236-0:ℕ):ℝ)*log 3+1 < 3*((128:ℕ):ℝ)*log 2 := by
    obtain ⟨h2,_,_,h3⟩ := bandas_log
    norm_num
    linarith
  rcases hx with hx|hy|hz
  · have := h.razon (Nat.zero_le _) (Nat.zero_le _) hb
    omega
  · have := h.sigue.razon (Nat.zero_le _) (Nat.zero_le _) hb
    omega
  · have := h.sigue.sigue.razon (Nat.zero_le _) (Nat.zero_le _) hb
    omega

def topeTercios : ℕ := 2451557791249091011

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 300 in
theorem TresCorta.tope (h : TresCorta l x y z) (hx : x<2^130) : l<topeTercios := by
  unfold topeTercios
  obtain ⟨ha,hb,hc⟩ := h.caben (Or.inl hx)
  by_cases hl : l<630118245525664765
  · omega
  have minimo {u v : ℕ} (hr : Rotacion (3*l) u v) (hu : u<2^258) (hv : v<2^258) :
      75≤desacuerdos l u v := by
    by_contra! hh
    have ht := plazo_desacuerdos hu hv (Nat.le_of_lt_succ hh)
      (girar_par hr l (by omega)).1.distinta
    have : plazoD 258 74<630118245525664765 := by decide +kernel
    omega
  have hr : ((236-75:ℕ):ℝ)*log 3+1 < 3*((86:ℕ):ℝ)*log 2 := by
    obtain ⟨h2,_,_,h3⟩ := bandas_log
    norm_num
    linarith
  have := h.razon (minimo h.rot ha hb) (minimo h.toTercios.sigue.rot hb hc) hr
  have ht := h.plazo h.pocos (by omega : x<2^216) (by omega) (by omega)
  exact ht.trans (by decide +kernel)

#print axioms TresCorta.razon
#print axioms TresCorta.caben
#print axioms TresCorta.tope
end Camaleonas
