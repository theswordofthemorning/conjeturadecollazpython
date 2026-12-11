import Pandas

namespace VentanasCarga

/-- En una octava y<=n<2y, residuo <3/2 fija la celda de la potencia de tres. -/
theorem celda (y n p d : ℕ) (hy : y ≤ n) (hn : n < 2*y) (hp : 0 < p)
    (h1 : n*p ≤ d) (h2 : 2*d < 3*(n*p)) :
    y*p ≤ d ∧ d < 3*(y*p) := by
  constructor
  · exact le_trans (Nat.mul_le_mul_right p hy) h1
  · have hc := Nat.mul_lt_mul_of_pos_right hn hp
    nlinarith

theorem celdas_disjuntas {y a b d : ℕ} (ha : y*3^a ≤ d) (hb : d < y*3^(b+1)) :
    a ≤ b := by
  by_contra h
  have hab : b+1 ≤ a := by omega
  have hpow : (3:ℕ)^(b+1) ≤ 3^a := Nat.pow_le_pow_right (by decide) hab
  have := Nat.mul_le_mul_left y hpow
  omega

/-- Escala y signo del reloj reagrupado. A=log_2(3), B=2-A,
    v=log_2(2y), j=q+2m y w=q+B*m-v. -/
theorem centro (A B q m v : ℝ) (h : A+B=2) :
    B*(q+2*m)-2*v = -A*q + 2*(q+B*m-v) := by
  nlinarith [congrArg (fun t : ℝ => t*q) h]

/-- Transporte de congruencias desde un impar x pasando primero por (3x+1)/2. -/
theorem correccion_dos (x u v f S : ℤ)
    (h : 2*u=3*x+1) (g : 9*v=S*u-f-3) :
    18*v=3*S*x+S-2*f-6 := by
  nlinarith [congrArg (fun t : ℤ => S*t) h]

theorem cola_residuo : (1:ℚ)/5248 < 1/4096 := by norm_num
theorem guarda_reloj :
    (1910000000:ℚ) < (2^35*19/12)/(41*(694/1000)) := by norm_num

/-- Las cuatro clases 99,...,102 tienen la misma firma a ocho pasos. -/
theorem firma_cuatro : ∀ i : Fin 4,
    AlpacasGarner.sx 8 (99+(i.val:ℤ)) = 11 ∧
    AlpacasGarner.sp 8 (99+(i.val:ℤ)) = 3 := by decide

/-- En una palabra con o impares seguidos, la diferencia de cargas
    es estrictamente negativa si su longitud e es menor que 2o. -/
theorem cambio_carga (ex ox ez oz e o : ℤ)
    (he : ex = ez+e) (ho : ox = oz+o) (h : e < 2*o) :
    (ex-2*ox) - (ez-2*oz) = e-2*o ∧ ex-2*ox < ez-2*oz := by omega

theorem prefijo_interrumpe : AlpacasGarner.sx 19 593919 = 602023 ∧
    AlpacasGarner.sp 19 593919 = 12 := by decide

/-- Error de redondeo en dos extremos con divisiones euclideas por d. -/
theorem error_pieza (a b d ma mb ra rb : ℤ)
    (ha : a = d*ma+ra) (hb : b = d*mb+rb)
    (hra : 0 ≤ ra ∧ ra < d) (hrb : 0 ≤ rb ∧ rb < d) :
    |(b-a)-d*(mb-ma)| ≤ d-1 := by
  have h : (b-a)-d*(mb-ma) = rb-ra := by rw [ha, hb]; ring
  rw [h, abs_le]
  omega

/-- La corrección por la potencia elegida es menor que la separación
    de dos entradas consecutivas, con la potencia principal 2^24. -/
theorem orden_inversas (x y u v a b : ℤ) (hxy : x < y)
    (hu : 9*u = 16777216*x-a-3) (hv : 9*v = 16777216*y-b-3)
    (ha : 0 ≤ a) (hb : b ≤ 262144) : u < v := by omega

theorem exponentes_unidades : ∀ x : Fin 27, x.val % 3 ≠ 0 →
    ∃ f : Fin 18, (2^(f.val+1)+12) % 27 = (2^24*x.val) % 27 := by decide

end VentanasCarga

#print axioms VentanasCarga.celda
#print axioms VentanasCarga.celdas_disjuntas
#print axioms VentanasCarga.centro
#print axioms VentanasCarga.correccion_dos
#print axioms VentanasCarga.cola_residuo
#print axioms VentanasCarga.guarda_reloj

#print axioms VentanasCarga.firma_cuatro
#print axioms VentanasCarga.cambio_carga
#print axioms VentanasCarga.prefijo_interrumpe
#print axioms VentanasCarga.error_pieza
#print axioms VentanasCarga.orden_inversas
#print axioms VentanasCarga.exponentes_unidades
