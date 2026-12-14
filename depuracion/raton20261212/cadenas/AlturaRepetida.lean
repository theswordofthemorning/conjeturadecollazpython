/- Una longitud por encima de log₂(3) veces el período obliga a
   cierta altura, incluso antes de mirar los demás bloques. -/
import InversionPeriodos
namespace Camaleonas.Repeticiones
open Salidas Intervalos Huecos Subespacios TresUnos Finset
variable {d e x n b K t : ℕ} {p : Parte}

theorem potencia_inicial (hp : Palabra x n p) (hs : SinRetorno x p)
    (ht : p.h<p.l) : 2^p.l<3^p.h*(iterar p.a x+1) := by
  have hd := divisible (paridades hp le_rfl)
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow] at hd
  have hv := Nat.le_of_dvd (Int.natAbs_pos.mpr
    (show (iterar p.a x:ℤ)-iterar (p.a+p.h) x≠0 by have := hs ht; omega)) hd
  have hm : 2^(p.l-p.h)<max (iterar p.a x+1) (iterar (p.a+p.h) x+1) :=
    hv.trans_lt (by omega)
  have ha := altura_desde_par p.h (iterar p.a x)
  rw [←sumar] at ha
  have hi := Nat.mul_lt_mul_of_pos_left hm (by positivity : 0<2^p.h)
  rw [←pow_add, Nat.add_sub_of_le ht.le,mul_max_of_nonneg _ _ (by positivity)] at hi
  exact hi.trans_le (max_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)) ha)

structure Repite (d e : ℕ) (p : Parte) : Prop where
  compara : p.h<p.l
  larga : e*p.h≤d*p.l

theorem altura_inicial (hp : Palabra x n p) (hs : SinRetorno x p)
    (hd : 0<d) (he : 2*3^d≤2^e) (hr : Repite d e p) :
    2^p.h<(iterar p.a x+1)^d := by
  have hu := Nat.pow_lt_pow_left (potencia_inicial hp hs hr.compara) hd.ne'
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm p.h,mul_comm p.l] at hu
  have hi := Nat.pow_le_pow_right (by decide : 0<2) hr.larga
  have hv := Nat.pow_le_pow_left he p.h
  rw [mul_pow,←pow_mul,←pow_mul] at hv
  exact lt_of_mul_lt_mul_left (show 3^(d*p.h)*2^p.h<3^(d*p.h)*(iterar p.a x+1)^d by
    rw [mul_comm (3^_) (2^_)]; exact hv.trans_lt (hi.trans_lt hu)) (by positivity)

theorem altura_inversa (t x : ℕ) : x+1≤2^t*(iterar t x+1) := by
  induction t generalizing x with
  | zero => simp [iterar]
  | succ t ih =>
    have hu : x+1≤2*(T x+1) := by unfold T; split <;> omega
    rw [pow_succ',mul_assoc,iterar]
    exact hu.trans (Nat.mul_le_mul_left _ (ih (T x)))

theorem altura_tramo (hp : Palabra x n p) (hs : SinRetorno x p)
    (hd : 0<d) (he : 2*3^d≤2^e) (hr : Repite d e p)
    (hg : b+p.a<K*p.h) (ht : 2*d*t<p.h) :
    2^(b+(p.a+t))<(iterar (p.a+t) x+1)^(2*d*(K+1)) := by
  have hi := altura_inicial hp hs hd he hr
  have hu := altura_inversa t (iterar p.a x)
  rw [←sumar] at hu
  have hv := hi.trans_le (Nat.pow_le_pow_left hu d)
  rw [mul_pow,←pow_mul,mul_comm t] at hv
  have h2 := Nat.pow_lt_pow_left hv (by decide : 2≠0)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm d 2,mul_comm (d*t) 2,←mul_assoc] at h2
  have h3 := Nat.pow_le_pow_right (by decide : 0<2) ht.le
  have h4 : 2^p.h<(iterar (p.a+t) x+1)^(2*d) := by
    by_contra! hc
    have hh := Nat.mul_le_mul h3 hc
    rw [←pow_add] at hh
    exact (not_lt_of_ge (hh.trans (Nat.pow_le_pow_right (by decide) (by omega)))) h2
  have hj : t<p.h := by have := Nat.mul_le_mul_right t hd; rw [mul_assoc] at ht; omega
  have hz := Nat.pow_lt_pow_left h4 (by omega : K+1≠0)
  rw [←pow_mul,←pow_mul,mul_comm p.h,add_mul,one_mul] at hz
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans_lt hz

#print axioms potencia_inicial
#print axioms altura_inicial
#print axioms altura_inversa
#print axioms altura_tramo
end Camaleonas.Repeticiones
