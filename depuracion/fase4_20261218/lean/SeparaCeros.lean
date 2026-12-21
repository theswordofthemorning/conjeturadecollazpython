import RachaDeCorte
import Mathlib.Data.Nat.ModEq

namespace TramoFinal
variable {u v w s t : Pal} {a d q L : ℕ}

/-- En la cola de referencia quedan suficientes unos para que su
aporte quepa en el módulo de la otra. -/
theorem bajo_el_modulo (hl : (I L ++ s).length = t.length)
    (hL : 3*ceros t ≤ L) : aporte (I L ++ s) < 3^unos t := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hL
  have h : 2^L*3^ceros t ≤ (3:ℕ)^L := by
    rw [hr,pow_add,pow_add,mul_right_comm]
    exact Nat.mul_le_mul (cubos _) (Nat.pow_le_pow_left (by decide) _)
  rw [prefijo]
  apply Nat.lt_of_mul_lt_mul_right (a:=3^ceros t)
  rw [←pow_add,largo,←hl,List.length_append,largo_I,pow_add,mul_right_comm]
  exact Nat.mul_lt_mul_of_le_of_lt h (chica s) (by positivity)

/-- Se cancela la potencia completa de dos del prefijo antes de
comparar los restos, cualquiera que sea la longitud del prefijo. -/
theorem separar_negativo (hl : (false::I d).length = v.length)
    (hm : unos t ≤ d+unos s)
    (hs : aporte s < 3^unos t) (ht : aporte t < 3^unos t)
    (he : aporte ((false::I d)++s) + 3^unos (v++t)*a = aporte (v++t)) :
    aporte s = aporte t ∧ 3^unos s * aporte (false::I d) ≤ 3^unos t * aporte v := by
  rw [aporta_suma,aporta_suma,hl,unos_suma,Nat.add_comm (unos v),pow_add,
    mul_assoc _ (3^unos v),add_right_comm] at he
  have g : 3^unos t ∣ 3^unos s * aporte (false::I d) := by
    rw [aporte,aporte_I,unos_I,mul_zero,zero_add,←pow_add,Nat.add_comm]
    exact Nat.pow_dvd_pow _ hm
  have p : 3^unos t ∣ 3^unos s * aporte (false::I d) + 3^unos t * (3^unos v*a) :=
    Nat.dvd_add g (dvd_mul_right _ _)
  have m : 3^unos t ∣ 3^unos t * aporte v := dvd_mul_right _ _
  have c : 3^unos s * aporte (false::I d) + 3^unos t * (3^unos v*a) ≡
      3^unos t * aporte v [MOD 3^unos t] := by
    exact (Nat.mod_eq_zero_of_dvd p).trans (Nat.mod_eq_zero_of_dvd m).symm
  have e : 2^v.length*aporte s ≡ 2^v.length*aporte t [MOD 3^unos t] :=
    Nat.ModEq.add_left_cancel c (by rw [he])
  have co : (3^unos t).Coprime (2^v.length) := Nat.Coprime.pow _ _ (by decide)
  have eq := (Nat.ModEq.cancel_left_of_coprime co e).eq_of_lt_of_lt hs ht
  rw [eq] at he
  exact ⟨eq,le_trans (Nat.le_add_right _ _) (Nat.add_right_cancel he).le⟩

theorem compara {d : ℕ} (hl : (false :: I d).length = v.length)
    (h : 3^unos s * aporte (false :: I d) ≤ 3^unos t * aporte v) :
    unos s ≤ unos t := by
  rw [aporte,aporte_I,unos_I,mul_zero,zero_add,← pow_add] at h
  have hv := Nat.mul_lt_mul_of_pos_left (chica v) (by positivity : 0<3^unos t)
  rw [←hl,List.length_cons,largo_I,←pow_add] at hv
  have h₂ := lt_of_le_of_lt h hv
  by_contra! c
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<3)
    (by omega : unos t + (d+1) ≤ unos s + d))) h₂

end TramoFinal

#print axioms TramoFinal.separar_negativo
#print axioms TramoFinal.compara
