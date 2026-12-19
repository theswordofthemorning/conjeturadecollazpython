import Desde128

/-!
  El margen del lado izquierdo refuerza la condición de peso de Banthia.
  La recta resultante es necesaria sin límite en el reloj del origen.
-/
namespace Letras
open Raices Salidas Reinicios Precio PrecioLateral QuinceMenos
set_option exponentiation.threshold 9000
set_option maxHeartbeats 1500000

def umbral (j : ℕ) := 4961*j/7863 + 1

theorem margen : 3^4961 * (B+1)^7863 < (2*B)^7863 := by decide +kernel

theorem salto_umbral (j : ℕ) :
    umbral j ≤ umbral (j+1) ∧ umbral (j+1) ≤ umbral j + 1 := by
  unfold umbral
  omega

theorem estricta {j u : ℕ} (hj : 0 < j)
    (he : (2*B)^j ≤ 3^u * (B+1)^j) : umbral j ≤ u := by
  unfold umbral
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by decide)]
  by_contra! hu
  have v := Nat.pow_le_pow_left he 7863
  rw [← pow_mul, mul_pow (3^u) ((B+1)^j), ← pow_mul, ← pow_mul,
      mul_comm j 7863] at v
  have q := Nat.pow_lt_pow_left margen hj.ne'
  rw [mul_pow, ←pow_mul, ←pow_mul, ←pow_mul] at q
  exact v.not_gt ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (show 0<3 by decide) hu)).trans_lt q)

theorem precio_minimo {m : ℕ} (h : 1<m) (hm : Minimo m) (j : ℕ) :
    (2*B)^j * iterar j m ≤ 3^peso j m * (B+1)^j * m := by
  rw [mul_pow]
  refine Precio.superior _ _ fun i _ => ?_
  exact (show 67108864 ≤ 75497472 by decide).trans ((borde h hm).trans
    (hm.2 _ (BasesPadres.positivo i _ hm.1) (adelante _ _)))

theorem central {m j : ℕ} (h : 1<m) (hm : Minimo m) (hj : 0<j) :
    umbral j ≤ peso j m := by
  have a := hm.2 _ (BasesPadres.positivo j _ hm.1) (adelante _ _)
  refine estricta hj (Nat.le_of_mul_le_mul_right ?_ hm.1)
  exact (Nat.mul_le_mul_left _ a).trans (precio_minimo h hm j)

theorem lateral {m j s : ℕ} (h : 1<m) (hm : Minimo m) (hj : 0<j)
    (he : Elige (iterar j m) s) : umbral j + 1 ≤ peso j m + s := by
  have c := central h hm hj
  by_cases hs : s=0
  · have d := margen_izquierdo hm h (by rwa [hs] at he : Elige (iterar j m) 0)
    obtain ⟨k,r⟩ := Nat.exists_eq_succ_of_ne_zero (show peso j m ≠ 0 by
      unfold umbral at c
      omega)
    have t := (Nat.mul_le_mul_left _ d).trans (precio_minimo h hm j)
    rw [r,pow_succ] at t
    have k' : umbral j ≤ k := by
      refine estricta hj (Nat.le_of_mul_le_mul_right ?_ (show 0 < 3*m by omega))
      convert t using 1
      ac_rfl
    omega
  omega

#print axioms margen
#print axioms estricta
#print axioms central
#print axioms lateral
end Letras
