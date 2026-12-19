import ReanudarLectura

/-!
  La longitud de la ventana reemplaza al tamaño del origen en el error.
  Se conserva el mismo signo de desigualdad en el último paso que entra
  por primera vez bajo la barrera.
-/
namespace Baile.Ruta
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve Ritmo Auditoria Salidas
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y z h H : ℕ} {ε u v : ℝ} {S : Finset ℕ}

namespace Medida
variable {M : Medida}

theorem escala (hs : n≤1073741824*(h+1)) : 2*(n:ℝ)≤65536*radio h n := by
  have hi : (n:ℝ)≤1073741824*((h:ℝ)+1) := by exact_mod_cast hs
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (radio_pos h n))
  rw [mul_pow,mul_pow,radio,Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) n)]

theorem escala_larga (hs : 1073741824*(h+1)<n) (hb : b≤2*n) :
    limite h b ≤ 65536*radio h n := by
  have hi : 1073741824*((h:ℝ)+1)<n := by exact_mod_cast hs
  have hj : (b:ℝ)≤2*n := by exact_mod_cast hb
  have hk : 32768*((h:ℝ)+1)≤radio h n := by
    apply le_of_sq_le_sq _ (radio_pos h n)
    rw [mul_pow,radio,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hi.le (by positivity : (0:ℝ)≤(h:ℝ)+1)]
  have hl : radio h b≤2*radio h n := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (radio_pos h n))
    rw [mul_pow,radio,radio,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hj (by positivity : (0:ℝ)≤(h:ℝ)+1),
      show (0:ℝ)≤((h:ℝ)+1)*n by positivity]
  unfold limite
  linarith only [hl,hk,radio_pos h n]

theorem ventana (hm : 14≤m) (hf : Limpio h x) (hg : Despejado m x)
    (hq : M.Apto h x) (ha : Antes m x (a+n)) :
    M.valor (advance x a) n ≤ 65536*radio h n := by
  rcases le_or_gt n (1073741824*(h+1)) with hn|hn
  · exact (M.acotada ..).trans (escala hn)
  obtain ⟨t,ht,hr,hu⟩ := ultimo x a
  have hz := (grande hm).trans (ha t (by omega))
  have he : advance x a=advance (advance x t) (a-t) := by
    rw [←Slide.add,Nat.add_sub_of_le ht]
  rw [he]
  rcases le_or_gt (rango (advance x t)) (2*n) with hb|hb
  · exact (grueso hm (hf.sigue hr) (cola hg hr) (hq.sigue hr) (ha.sigue t)
      (by omega : a-t+n≤a+n-t)).trans (escala_larga hn hb)
  have hh := margen_inicial hf hr ht (by omega) (by omega) hu
  exact (hq t hr (by omega) (a-t) n (by omega)).trans
    (by linarith only [radio_pos h n])

def Normal (M : Medida) (x : ℕ) := ∀ a n, (∀ i, i < a+n → (rango x)^30 ≤ advance x i) →
    M.valor (advance x a) n ≤ 65536*radio (rango (rango x)) n

theorem convierte (hh : 1≤h) (hx : Ritmo.inicio h≤x) (hf : Limpio h x)
    (hg : Despejado (60*h) x) (hq : M.Apto h x) : M.Normal x := by
  obtain ⟨hl,hu⟩ := amplio hx
  intro a n ha
  apply (ventana (a:=a) (n:=n) (by omega) hf hg hq (fun i hi => hu.trans (ha i hi))).trans
  unfold radio
  gcongr
end Medida

#print axioms Medida.escala
#print axioms Medida.escala_larga
#print axioms Medida.ventana
#print axioms Medida.convierte
end
end Baile.Ruta
