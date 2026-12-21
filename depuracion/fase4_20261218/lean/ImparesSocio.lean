import Rastros

/- Los plazos de ambos recorridos son independientes. La barrera se
   expresa en impares del socio, sin presuponer que llegue pronto. -/
namespace ImparesSocio
open Salidas Reinicios Cota
variable {j p D B H m x a v z q : ℕ}

theorem racha (h : x+1=2^j*v) : iterar j x + 1 = 3^j*v := by
  induction j generalizing x v with
  | zero => simpa [iterar] using h
  | succ j ih =>
    rw [pow_succ',mul_assoc] at h
    have e : T x + 1 = 2^j*(3*v) := by
      rw [mul_left_comm]
      unfold T
      split <;> omega
    rw [iterar,pow_succ,mul_assoc]
    exact ih e

theorem altos (j a : ℕ) :
    2^j*(iterar j a+1) ≤ 3^peso j a*a + 3^j := by
  induction j generalizing a with
  | zero => simp [peso,iterar]
  | succ j ih =>
    have t : 2*T a ≤ 3^(a%2)*a+1 := by
      rcases Nat.mod_two_eq_zero_or_one a with b|b <;> simp [T,b] <;> omega
    have c := Nat.pow_le_pow_right (by decide : 0<3) (tope j (T a))
    rw [pow_succ',iterar,peso,pow_add,pow_succ',mul_assoc]
    have e := Nat.mul_le_mul_left (3^peso j (T a)) t
    calc
      _ ≤ 2*(3^peso j (T a)*T a+3^j) := Nat.mul_le_mul_left _ (ih _)
      _ = 3^peso j (T a)*(2*T a)+2*3^j := by ring
      _ ≤ 3^peso j (T a)*(3^(a%2)*a+1)+2*3^j := Nat.add_le_add_right e _
      _ = 3^(a%2)*3^peso j (T a)*a+3^peso j (T a)+2*3^j := by ring
      _ ≤ _ := by omega

theorem mas_largo (h : x+1=2^j*v) (hl : m<x)
    (e : iterar D m = iterar j x) : j<D := by
  by_contra! hu
  have s := altos D m
  have p : 3^peso D m ≤ 3^D := Nat.pow_le_pow_right (by decide) (tope _ _)
  have a : 2^D*(iterar D m+1) < 3^D*(x+1) := by
    calc
      _ ≤ 3^D*m+3^D := s.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ p) _)
      _ = 3^D*(m+1) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  rw [e,racha h,h] at a
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [pow_add,pow_add] at a
  have u := Nat.pow_le_pow_left (by decide : 2≤3) l
  apply a.not_ge
  calc
    _ ≤ 3^D * (2^D * 3^l * v) := by gcongr
    _ = _ := by ring

theorem intervalo (h : x+1=2^j*v) (e : iterar j z = iterar j x) :
    3^(j-peso j z)*x ≤ z ∧ z < 3^(j-peso j z)*(x+1) := by
  have g := altos j z
  have c := BasesPadres.cota j z
  have t : 3^j = 3^peso j z * 3^(j-peso j z) := by
    rw [←pow_add,Nat.add_sub_of_le (tope _ _)]
  have l : 2^j*(iterar j z+1) = 3^j*(x+1) := by
    rw [e,racha h,h]
    ring
  rw [l] at g
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^peso j z)
    rw [←mul_assoc,←t]
    rw [mul_add,mul_one] at g
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a:=3^peso j z)
    rw [←mul_assoc,←t,←l]
    exact lt_of_le_of_lt c (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))

theorem compacto (e : m < 2^p*v) : iterar p m < 3^peso p m*v := by
  induction p generalizing m v with
  | zero => simpa [peso,iterar] using e
  | succ p ih =>
    rw [pow_succ',mul_assoc] at e
    have b : T m < 2^p*(3^(m%2)*v) := by
      rw [mul_left_comm]
      rcases Nat.mod_two_eq_zero_or_one m with k|k <;> simp [T,k] <;> omega
    rw [iterar,peso,pow_add,mul_comm (3^(m%2)),mul_assoc]
    exact ih b

theorem multiplos (p v : ℕ) : peso p (2^p*v)=0 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [peso,pow_succ',mul_assoc,show T (2*(2^p*v))=2^p*v by simp [T]]
    simp [ih]


theorem sin_traslado (hq : 0<q) (hm : m<x)
    (he : q*x ≤ iterar p m ∧ iterar p m < q*(x+1))
    (hd : 3^peso p m ∣ q*x) : False := by
  obtain ⟨b,hb⟩ := hd
  have l : 2^p*b ≤ m := by
    by_contra! h
    exact (compacto h).not_ge (hb ▸ he.1)
  have u : 2^p*q<3^peso p m := by
    apply Nat.lt_of_mul_lt_mul_right (a:=x)
    rw [mul_assoc,hb,mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt l hm) (by positivity)
  have a : m < 2^p*b + 1 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^peso p m)
    calc
      _ ≤ 2^p * iterar p m := BasesPadres.cota p m
      _ < 2^p * (q*(x+1)) := Nat.mul_lt_mul_of_pos_left he.2 (by positivity)
      _ = 2^p*(3^peso p m*b)+2^p*q := by rw [mul_add q,mul_one,hb,mul_add]
      _ < 2^p*(3^peso p m*b)+3^peso p m := Nat.add_lt_add_left u _
      _ = _ := by ring
  have r : m = 2^p*b := by omega
  rw [r,multiplos,pow_zero] at u
  exact u.not_ge (by exact Nat.mul_pos (by positivity) hq)

theorem barrera (h : 2^j ∣ x+1) (ht : 3^B ∣ x)
    (hm : m<x) (e : iterar D m = iterar j x) : j+B < peso D m := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨p,ed⟩ := Nat.exists_eq_add_of_le (mas_largo hv hm e).le
  rw [add_comm] at ed
  subst D
  rw [Salidas.sumar] at e
  rw [sumaPeso]
  by_contra! hb
  apply sin_traslado (by positivity) hm (intervalo hv e)
  have c : peso p m ≤ (j-peso j (iterar p m))+B := by omega
  exact dvd_trans (pow_dvd_pow (3 : ℕ) c) (by
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ ht)

theorem relojes (h : 2^H ∣ x+1) (ht : 3^B ∣ x) (hi : j ≤ H)
    (hm : m<x) (e : iterar D m = iterar j x) : j+B < D :=
  lt_of_lt_of_le (barrera (dvd_trans (pow_dvd_pow 2 hi) h) ht hm e) (tope _ _)

end ImparesSocio
#print axioms ImparesSocio.barrera
#print axioms ImparesSocio.relojes
