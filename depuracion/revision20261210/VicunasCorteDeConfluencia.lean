import VicunasAditivoMaximo
import VicunasMenores

namespace VicunasCorteDeConfluencia
open VicunasAditivoMaximo

/-- La misma palabra une el corte positivo y el firmado con sus dos destinos. -/
theorem traslado_del_corte (w : List Bool) (v : ℕ) (x d c : ℚ)
    (longitud : impares w + v = w.length) (firmado : ganancia w * (-d) + c = -1) :
    ganancia w * (3^v * (x + 1) - d) + c = (3/2 : ℚ)^w.length * (x+1) - 1 := by
  have escala : ganancia w * 3^v = (3/2 : ℚ)^w.length := by
    rw [ganancia, div_pow, ← longitud]
    rw [pow_add (3 : ℚ)]
    ring
  calc
    _ = (ganancia w * 3^v)*(x+1) + (ganancia w * (-d) + c) := by ring
    _ = _ := by rw [escala, firmado]; ring

/-- Toda rama nueva, con al menos una división, se corta por encima del ciclo. -/
theorem corte_mayor_que_tres (k d : ℕ) (hd : d ≤ 2^(k+1)) :
    4 ≤ 2*3^(k+1) - d := by
  have orden : 2^(k+1) < 3^(k+1) := Nat.pow_lt_pow_left (by decide) (by omega)
  have base : 3 ≤ 3^(k+1) := by
    have pos := Nat.pow_pos (by decide : 0 < 3) (n := k)
    rw [pow_succ]
    omega
  omega

theorem segundo_origen (k : ℕ) :
    VicunasMenores.I 2 (4*k+1) = 3*k+1 := by
  have p : VicunasMenores.T (4*k+1) = 6*k+2 := by unfold VicunasMenores.T; split <;> omega
  have q : VicunasMenores.T (6*k+2) = 3*k+1 := by unfold VicunasMenores.T; split <;> omega
  simp [VicunasMenores.I, p, q]

theorem treinta_y_dos_impares (u : ℕ)
    (h : (3:ℚ)*1048576/8 < (3/2:ℚ)^u) : 32 ≤ u := by
  by_contra bajo
  have hu : u ≤ 31 := by omega
  have potencia := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3/2) hu
  have techo : (3/2:ℚ)^31 < 3*1048576/8 := by norm_num
  exact (lt_irrefl _) ((h.trans_le potencia).trans techo)

theorem vueltas_del_corte : (1048576:ℚ) < (4/3:ℚ)^61 := by norm_num

end VicunasCorteDeConfluencia

#print axioms VicunasCorteDeConfluencia.traslado_del_corte
#print axioms VicunasCorteDeConfluencia.corte_mayor_que_tres
#print axioms VicunasCorteDeConfluencia.segundo_origen
#print axioms VicunasCorteDeConfluencia.treinta_y_dos_impares
#print axioms VicunasCorteDeConfluencia.vueltas_del_corte
