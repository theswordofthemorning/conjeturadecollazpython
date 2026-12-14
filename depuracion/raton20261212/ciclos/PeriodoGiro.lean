/- Un desacuerdo por ventana de altura acotada limita la contribución
   de las entradas pequeñas al producto de la vuelta completa. -/
import CantidadGiros
namespace Camaleonas
open Salidas TresUnos Finset Real
variable {n x y L S : ℕ}

theorem error_por_altura (hx : 2^71≤x) :
    3*2^71*errorImpar x ≤ (if x<2^130 then (1:ℝ) else 0)+1/2^59 := by
  have hp : 0<x := by omega
  have hu := mul_le_mul_of_nonneg_left (signo_error hp).2 (show (0:ℝ)≤3*2^71 by positivity)
  apply le_trans hu
  rw [mul_one_div,div_le_iff₀ (by positivity : (0:ℝ)<3*x)]
  split
  · have ht : (2:ℝ)^71≤x := by exact_mod_cast hx
    linarith
  · rename_i h
    have ht : (2:ℝ)^130≤x := by exact_mod_cast Nat.le_of_not_gt h
    linarith

theorem brecha_por_giro (hr : Rotacion n x y) (hx : 2^71≤x)
    (hm : ∀ i, x≤ iterar i x) (hs : desacuerdos n x y≤S) :
    3*2^71*brechaCiclo n (peso n x) ≤
    (((130+siguienteAncho (S/2))*S:ℕ):ℝ)+n*(1/2^59) := by
  have ho := minimo_impar (by omega : 0<x) hm
  rw [(vuelta_log (by omega) hr.longitud hr.vuelta ho).1,mul_sum]
  have hp := sum_le_sum (s:=range n) (fun i _ => error_por_altura (hx.trans (hm i)))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_boole] at hp
  have hu := (Nat.pow_le_pow_right (by decide : 0<3) (Nat.div_le_div_right hs)).trans (crece_ancho (S/2))
  have hc := cantidad_bajas hr hu 130 0
  rw [plazoD,Nat.mul_one] at hc
  have ht := hc.trans (Nat.mul_le_mul_left _ hs)
  exact hp.trans (add_le_add_left (Nat.cast_le.mpr ht) _)

/-- Una escala incluye sólo la implicación desde el mínimo y su piso.
    No es necesaria la hipótesis de Rhin en este tramo. -/
def EscalaGiro (L S : ℕ) : Prop :=
  ∀ {n x y : ℕ}, Rotacion n x y → 2^71≤x → (∀ i, x≤ iterar i x) →
    desacuerdos n x y≤S → 2^L≤n

theorem certificar_escala {a b : ℕ} (hL : L≤59) (hb : 0<b)
    (hnum : ((130+siguienteAncho (S/2))*S+1)*b≤3*2^71*a)
    (hbanda : ∀ n q, n<2^L → 0<brechaCiclo n q → (a:ℝ)/b≤brechaCiclo n q) :
    EscalaGiro L S := by
  intro n x y hr hx hm hs
  apply Nat.le_of_not_gt
  intro hn
  have ho := minimo_impar (by omega : 0<x) hm
  have hp := (vuelta_log (by omega) hr.longitud hr.vuelta ho).2
  have h1 := brecha_por_giro hr hx hm hs
  have h2 : (n:ℝ)<2^59 := by
    exact_mod_cast hn.trans_le (Nat.pow_le_pow_right (by decide : 0<2) hL)
  have h3 : (((130+siguienteAncho (S/2))*S:ℕ):ℝ)+1≤3*2^71*((a:ℝ)/b) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<b)]
    exact_mod_cast hnum
  have h4 := mul_le_mul_of_nonneg_left (hbanda n _ hn hp) (show (0:ℝ)≤3*2^71 by positivity)
  linarith

theorem EscalaGiro.desde_fase (he : EscalaGiro L S) (hV : Verificacion71)
    (hr : Rotacion n x y) (hp : 0<x) (hm : ¬Copa.Llega x)
    (hs : desacuerdos n x y≤S) : 2^L≤n := by
  obtain ⟨i,hi,hl⟩ := indice_minimo hr.longitud hr.vuelta
  obtain ⟨ha,hb⟩ := girar_par hr i hi.le
  have hx : 2^71≤ iterar i x := by
    apply Nat.le_of_not_gt
    intro ht
    exact hm ((Copa.avanza x i).mp (hV _ (PasoGiro.iterado_positivo hp i) ht))
  exact he ha hx hl (hb.le.trans hs)

#print axioms brecha_por_giro
#print axioms certificar_escala
#print axioms EscalaGiro.desde_fase
end Camaleonas
