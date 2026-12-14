/- Para vulnerar el umbral de los máximos, las dos entradas han de caber bajo la raíz de 2^h. -/
import NumeradorVariable

namespace Camaleonas
open Salidas TresUnos FrecuenciaSesentaTres

def limite (u : Nat) := if u=654 then 32 else if u=569 then 61 else 112
def gananciaDoble (u : Nat) := if u=654 then 0 else if u=569 then 32 else 75
def alturaDoble (u : Nat) := 2*limite u-gananciaDoble u

theorem lejos_uno {u q d w c b e f k a y : Nat} (he : Escalon u q d w c b e f)
    (hp : Perfil u q d c b k a y) : ¬ Antes y (u*k/2+80) := by
  rintro ⟨i,hi,hz⟩
  have hk := hp.escala
  have hl : i+2≤u*k := by cases he <;> omega
  let t := u*k-2
  have ht : t+2=u*k := by unfold t; omega
  have hh := dos_ultimos he hp t ht
  have hv : iterar t y=1 ∨ iterar t y=2 := by
    have ht' : i+(t-i)=t := by omega
    rw [←ht',sumar,hz]
    exact (ciclo_chico _).1
  rcases hv with h|h <;> rw [h] at hh <;> revert hh <;> decide

theorem crecimiento_mitad {u q d w c b e f k a y : Nat} (he : Escalon u q d w c b e f)
    (hp : Perfil u q d c b k a y) :
    2*(100*peso (u*k/2) y) ≤ 2*(63*(u*k/2)) + 63*(gananciaDoble u*k) := by
  have hk := hp.escala
  have ha := (cortes_de_perfil he hp).1
  have hs := hp.final_alto (u*k/2) (by omega) (by omega)
  cases he <;> simp only [gananciaDoble,↓reduceIte,show ¬569=654 by decide,
    show ¬449=654 by decide,show ¬449=569 by decide] <;> omega

set_option exponentiation.threshold 900 in
theorem margen_caja {u q d w c b e f : Nat} (he : Escalon u q d w c b e f) :
    2^(10*d+8) < 3^(10*w)*2^(5*alturaDoble u) ∧
    alturaDoble u+gananciaDoble u=2*limite u := by
  cases he <;> decide +kernel

theorem origen_caja {u q d w c b e f k y : Nat} (he : Escalon u q d w c b e f)
    (hk : 0<k) (hc : 3^(w*k)*y≤2^(d*k+4*k/5)) :
    y^2 < 2^(alturaDoble u*k) := by
  have hm := Nat.pow_lt_pow_left (margen_caja he).1 (Nat.ne_of_gt hk)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at hm
  have hh := Nat.pow_le_pow_left hc 10
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hh
  have hb := Nat.lt_of_le_of_lt (Nat.le_trans hh (Nat.pow_le_pow_right (by decide)
    (show (d*k+4*k/5)*10≤(10*d+8)*k by grind))) hm
  rw [show w*k*10=10*w*k by ac_rfl] at hb
  have ht := Nat.lt_of_mul_lt_mul_left hb
  apply (Nat.pow_lt_pow_iff_left (n:=5) (by decide)).mp
  rw [←Nat.pow_mul,←Nat.pow_mul,show alturaDoble u*k*5=5*alturaDoble u*k by ac_rfl]
  exact ht

theorem caja_por_peso {u q d w c b e f k y : Nat} (he : Escalon u q d w c b e f)
    (hk : 0<k) (hy : 0<y) (hn : ¬ Antes y (u*k/2+80))
    (hs : 2*(100*peso (u*k/2) y) ≤ 2*(63*(u*k/2)) + 63*(gananciaDoble u*k))
    (hc : 3^(w*k)*y≤2^(d*k+4*k/5)) :
    max y (iterar (u*k/2) y) < 2^(limite u*k) := by
  have ht := origen_caja he hk hc
  have hm := (margen_caja he).2
  have hd : alturaDoble u*k+gananciaDoble u*k=2*(limite u*k) := by
    rw [←Nat.add_mul,hm,Nat.mul_assoc]
  apply Nat.max_lt.mpr
  constructor
  · apply (Nat.pow_lt_pow_iff_left (n:=2) (by decide)).mp
    rw [←Nat.pow_mul]
    exact Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega))
  have h₁ := Nat.pow_le_pow_left (FrecuenciaSesentaTres.producto hy hn).2 2
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
      Nat.mul_comm (63*(u*k/2)) 2,Nat.mul_comm (100*peso _ _) 2] at h₁
  have h₂ := Nat.le_trans h₁ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) hs))
  rw [Nat.pow_add 2 (2*(63*(u*k/2))),Nat.mul_assoc] at h₂
  have h₃ := Nat.le_of_mul_le_mul_left h₂ (Nat.pow_pos (by decide))
  have h₄ := Nat.pow_lt_pow_left ht (by decide : 63≠0)
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm 2 63] at h₄
  have h₅ := Nat.lt_of_le_of_lt h₃ (Nat.mul_lt_mul_of_pos_left h₄ (Nat.pow_pos (by decide)))
  rw [←Nat.pow_add] at h₅
  apply (Nat.pow_lt_pow_iff_left (n:=63*2) (by decide)).mp
  rw [←Nat.pow_mul,show limite u*k*(63*2)=63*(gananciaDoble u*k)+(alturaDoble u*k)*63 by omega]
  exact h₅

theorem caja {u q d w c b e f k a y : Nat} (he : Escalon u q d w c b e f)
    (hp : Perfil u q d c b k a y) (hc : 3^(w*k)*y≤2^(d*k+4*k/5)) :
    max y (iterar (u*k/2) y) < 2^(limite u*k) := by
  have hy : 0<y := by have := hp.unidad; omega
  exact caja_por_peso he hp.escala hy (lejos_uno he hp) (crecimiento_mitad he hp) hc

theorem cuadrado_caja {u q d w c b e f k a y : Nat} (he : Escalon u q d w c b e f)
    (hp : Perfil u q d c b k a y) (hc : 3^(w*k)*y≤2^(d*k+4*k/5)) :
    (max y (iterar (u*k/2) y))^2 < 2^(u*k/2) := by
  have ht := Nat.pow_lt_pow_left (caja he hp hc) (by decide : 2≠0)
  rw [←Nat.pow_mul] at ht
  apply Nat.lt_of_lt_of_le ht
  apply Nat.pow_le_pow_right (by decide)
  cases he <;> simp [limite] <;> omega

#print axioms lejos_uno
#print axioms origen_caja
#print axioms caja
#print axioms cuadrado_caja
end Camaleonas
