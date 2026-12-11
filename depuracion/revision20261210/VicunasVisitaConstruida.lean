import VicunasMenores

namespace VicunasMenores

/-- En coordenadas enteras z=y+1−p(x+1), paso impar común y paso par común.
La última igualdad usa p=3k para la bajada de nivel por impar y par. -/
theorem maniobras_peso (p k u v : ℤ) :
    2 * (3*v+2+1 - p*(3*u+2+1)) = 3 * (2*v+1+1 - p*(2*u+1+1)) ∧
    2 * (v+1 - p*(u+1)) = (2*v+1 - p*(2*u+1)) - (p-1) ∧
    2 * (v - k*(3*u+2)) = (2*v - (3*k)*(2*u+1)) - k := by
  constructor
  · ring
  constructor <;> ring

private theorem bloque_uno (v : ℕ) :
    I 2 (4*v+1) = 3*v+1 ∧ S 2 (4*v+1) = 1 := by
  have h : T (4*v+1) = 6*v+2 := by unfold T; split <;> omega
  have k : T (6*v+2) = 3*v+1 := by unfold T; split <;> omega
  simp only [I, S, h, k, true_and]
  omega

private theorem bloque_dos (v : ℕ) :
    I 2 (4*v+2) = 3*v+2 ∧ S 2 (4*v+2) = 1 := by
  have h : T (4*v+2) = 2*v+1 := by unfold T; split <;> omega
  have k : T (2*v+1) = 3*v+2 := by unfold T; split <;> omega
  simp only [I, S, h, k, true_and]
  omega

/-- Distancia 4k+1. Se preserva el peso y la nueva distancia es 3k+1. -/
theorem acercar_uno (v k : ℕ) :
    I 2 (4*v+1) + (3*k+1) = I 2 (4*v+1+(4*k+1)) ∧
    S 2 (4*v+1) = S 2 (4*v+1+(4*k+1)) := by
  have h := bloque_uno v
  have h' := bloque_dos (v+k)
  rw [show 4*v+1+(4*k+1) = 4*(v+k)+2 by omega]
  omega

/-- Distancia 4k+3. Se preserva el peso y la nueva distancia es 3k+2. -/
theorem acercar_tres (v k : ℕ) :
    I 2 (4*v+2) + (3*k+2) = I 2 (4*v+2+(4*k+3)) ∧
    S 2 (4*v+2) = S 2 (4*v+2+(4*k+3)) := by
  have h := bloque_dos v
  have h' := bloque_uno (v+k+1)
  rw [show 4*v+2+(4*k+3) = 4*(v+k+1)+1 by omega]
  omega

theorem cierre_distancia_uno (v : ℕ) :
    I 3 (8*v+4) = I 3 (8*v+5) ∧ S 3 (8*v+4) = S 3 (8*v+5) := by
  have h : T (8*v+4) = 4*v+2 := by unfold T; split <;> omega
  have k : T (8*v+5) = 12*v+8 := by unfold T; split <;> omega
  have l : T (12*v+8) = 6*v+4 := by unfold T; split <;> omega
  have n : T (6*v+4) = 3*v+2 := by unfold T; split <;> omega
  have par := bloque_dos v
  change I 2 (T (8*v+4)) = I 3 (8*v+5) ∧
    (8*v+4)%2 + S 2 (T (8*v+4)) = S 3 (8*v+5)
  rw [h, par.1, par.2]
  simp only [I, S, k, l, n, true_and]
  omega

/-- Margen al final de la igualación, escrito sin logaritmos ni redondeos. -/
theorem margen_cuarto (b : ℕ) (hb : 140 ≤ b) :
    8192*(116+4*b)*8^b < 9^b := by
  induction b, hb using Nat.le_induction with
  | base => decide +kernel
  | succ b hb ih =>
    have h : 8*(8192*(116+4*(b+1))) ≤ 9*(8192*(116+4*b)) := by omega
    have hh := Nat.mul_le_mul_right (8^b) h
    rw [pow_succ, pow_succ]
    nlinarith only [hh, Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 9)]

theorem bordes_prefijo : (6:ℕ)*8^16 < 9^16 ∧ 8192*1723*8^160 < (9:ℕ)^160 := by
  decide +kernel

end VicunasMenores

#print axioms VicunasMenores.maniobras_peso
#print axioms VicunasMenores.acercar_uno
#print axioms VicunasMenores.acercar_tres
#print axioms VicunasMenores.cierre_distancia_uno
#print axioms VicunasMenores.margen_cuarto
#print axioms VicunasMenores.bordes_prefijo
