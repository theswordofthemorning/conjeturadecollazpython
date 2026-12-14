/- Un factor exponencial en la raíz del presupuesto. Se admite un
   límite S que exceda la distancia real de las dos palabras. -/
import PeriodoUno
import CientoDos
namespace Camaleonas
open Salidas TresUnos Real

variable {h n x t s S : ℕ}

theorem raiz_recortada (hs : s≤S) (ht : 2*t^2≤S) : 2*(t-(S-s))^2≤s := by
  by_cases hd : t≤S-s
  · simp [Nat.sub_eq_zero_of_le hd]
  have he : t-(S-s)+(S-s)=t := by omega
  have hu : S-s+s=S := by omega
  have hv : (S-s)≤(S-s)^2 := by nlinarith
  nlinarith [congrArg (fun i : ℕ => i^2) he]

theorem completar_saldo (hs : s≤S)
    (hb : (n:ℝ)*(13/12:ℝ)^(t-(S-s))≤21*(S:ℝ)^2*alfaGiro^s) :
    (n:ℝ)*(13/12:ℝ)^t≤49*(S:ℝ)^2*alfaGiro^S := by
  have ha := alfa_positiva
  have hd : t-(t-(S-s))≤S-s := by omega
  have hv : (13/12:ℝ)^(t-(t-(S-s)))≤alfaGiro^(S-s) :=
    comparar_potencias (by norm_num) (by linarith [banda_alfa.1]) (by linarith [banda_alfa.1]) hd
  have he := mul_le_mul hb hv (by positivity) (by positivity)
  rw [mul_assoc,←pow_add,mul_assoc,←pow_add,
    show t-(S-s)+(t-(t-(S-s)))=t by omega,Nat.add_sub_of_le hs] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (S:ℝ)]) (by positivity))

theorem plazo_raiz (hR : CotaRhin) (hc : CicloPropio n x) (hh : 0<h) (hu : h<n)
    (hs : desacuerdos n x (iterar h x)≤S) (hp : 82≤S) (ht : 2*t^2≤S) :
    (n:ℝ)*(13/12:ℝ)^t≤49*(S:ℝ)^2*alfaGiro^S := by
  rcases distancias_variables hR hc hh hu hs hp with hd|hd
  · obtain ⟨u,hr,hm,hb⟩ := altura_desde_fase hR hc hh hu hs hp
    have he := paridad_rotacion (hc.rotacion hh hu)
    apply completar_saldo hs
    exact periodo_cercano hr hm hb hd hp (by omega) (raiz_recortada hs ht)
  have he : t≤S := by nlinarith
  have hv := mul_le_mul (periodo_lejano hp hd)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤13/12) he) (by positivity) (by positivity)
  rw [mul_assoc,←mul_pow] at hv
  have hl : 4/3*(13/12)≤alfaGiro := by linarith [banda_alfa.1]
  exact hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl S) (by positivity))

theorem giros_raiz (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (hu : h<n) (hs : desacuerdos n x (iterar h x)=s) :
    (n:ℝ)*(13/12:ℝ)^(Nat.sqrt (s/2))≤49*(s:ℝ)^2*alfaGiro^s := by
  have hp := (ciento_dos hV hR hc hh hu).trans hs.le
  apply plazo_raiz hR hc hh hu hs.le (by omega)
  have ht := Nat.sqrt_le (s/2)
  rw [pow_two]
  omega

#check plazo_raiz
#check giros_raiz
#print axioms plazo_raiz
#print axioms giros_raiz
end Camaleonas
