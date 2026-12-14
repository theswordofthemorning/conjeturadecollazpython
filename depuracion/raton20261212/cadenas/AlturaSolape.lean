/- Cuánto puede ahorrarse al registrar sólo el primer período.
   Este argumento no usa PrecioFijo. -/
import PeriodoVuelta
namespace Camaleonas.Repeticiones
open Salidas Intervalos Huecos Subespacios TresUnos Finset
variable {x n b d K t u r : ℕ} {p : Parte}

theorem inicio_grande (hp : Palabra x n p) (hs : SinRetorno x p) (ht : p.h<p.l) :
    ∃ u, (u=p.a ∨ u=p.a+p.h) ∧ 2^(p.l-p.h) < iterar u x+1 := by
  have hd := divisible (paridades hp le_rfl)
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow] at hd
  have hv := Nat.le_of_dvd (Int.natAbs_pos.mpr
    (show (iterar p.a x:ℤ)-iterar (p.a+p.h) x≠0 by have := hs ht; omega)) hd
  by_cases hu : iterar p.a x ≤ iterar (p.a+p.h) x
  · exact ⟨_,Or.inr rfl,hv.trans_lt (by omega)⟩
  exact ⟨_,Or.inl rfl,hv.trans_lt (by omega)⟩

theorem altura_solape (hd : 0<d) (ht : t<r-r/d)
    (hg : b+u<K*r) (hu : 2^r < iterar u x+1) :
    2^(b+(u+t))<(iterar (u+t) x+1)^(d*(K+1)) := by
  have ht' : t<r := ht.trans_le (Nat.sub_le _ _)
  have hi := altura_inversa t (iterar u x)
  rw [←sumar] at hi
  have hj := hu.trans_le hi
  have hw : 2^(r-t) < iterar (u+t) x+1 := by
    by_contra! he
    have hv := Nat.mul_le_mul_left (2^t) he
    rw [←pow_add,Nat.add_sub_of_le (show t≤r by omega)] at hv
    exact hj.not_ge hv
  have hh : r≤(r-t)*d := by
    exact (Nat.div_lt_iff_lt_mul hd).mp (show r/d<r-t by omega) |>.le
  have hz := Nat.pow_lt_pow_left ((Nat.pow_le_pow_right (by decide : 0<2) hh).trans_lt
    (by rw [pow_mul]; exact Nat.pow_lt_pow_left hw hd.ne' : 2^((r-t)*d)<(iterar (u+t) x+1)^d)) (by omega : K+1≠0)
  rw [←pow_mul,←pow_mul,mul_comm r,add_mul,one_mul] at hz
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans_lt hz

theorem desplazar (hb : 0<b) (hu : u≤t) (r : ℕ) : masa (b+t) r≤masa (b+u) r := by
  unfold masa suma
  apply sum_le_sum
  intro i _
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast show b+u+i≤b+t+i by omega

theorem ultimo (hb : 0<b) (d r : ℕ) :
    (d:ℝ)*masa (b+(r-r/d)) (r/d)≤masa b r := by
  let q := r/d
  have hu := Nat.mul_div_le r d
  have paso (k : ℕ) (hk : k≤d) :
      (k:ℝ)*masa (b+(r-q)) q≤masa b (k*q) := by
    induction k with
    | zero => simp [masa,suma]
    | succ k ih =>
      have hv := Nat.mul_le_mul_right q hk
      rw [Nat.succ_mul] at hv
      have hh : k*q≤r-q := by change d*q≤r at hu; omega
      have hz := desplazar hb hh q
      rw [Nat.cast_succ,add_mul,one_mul,Nat.succ_mul]
      exact (add_le_add (ih (by omega)) hz).trans
        (suma_partir b (k*q) q (fun _ => 1)).ge
  exact (paso d le_rfl).trans (hasta b hu)

#print axioms inicio_grande
#print axioms altura_solape
#print axioms desplazar
#print axioms ultimo
end Camaleonas.Repeticiones
