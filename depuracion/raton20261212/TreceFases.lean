/- Trece familias completas retiradas del criterio de siete saltos. -/
import PosicionesOnce

namespace Retiro
open Salidas Copa SieteRelojes Banda

def Impares (x : Nat) :=
  2^15 ∣ x+1 ∨
  2^22 ∣ x+5 ∨
  2^18 ∣ x+7 ∨
  2^22 ∣ x+17 ∨
  2^21 ∣ x+25 ∨
  2^44 ∣ x+55 ∨
  2^69 ∣ x+41 ∨
  2^71 ∣ x+61 ∨
  2^70 ∣ x+91

def Pares (x : Nat) :=
  2^53 ∣ x+10 ∨
  2^85 ∣ x+136 ∨
  2^72 ∣ x+68 ∨
  2^53 ∣ x+34

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem seguro472 {y i : Nat} (hy : 2^53 ∣ y+472) (hi : i<2^48) :
    ¬Pares (destino y i) := by
  rintro (h10|h136|h68|h34)
  · exact fuera (show Evita 472 10 276916613789631 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h10)
  · exact fuera (show Evita 472 136 50372854213576 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h136)
  · exact fuera (show Evita 472 68 46797039232130 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h68)
  · exact fuera (show Evita 472 34 131137523294499 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h34)

theorem seguro4666 {y i : Nat} (hy : 2^53 ∣ y+4666) (hi : i<2^48) :
    ¬Pares (destino y i) := by
  rintro (h10|h136|h68|h34)
  · exact fuera (show Evita 4666 10 4224558733496 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h10)
  · exact fuera (show Evita 4666 136 59155775868097 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h136)
  · exact fuera (show Evita 4666 68 55579960886651 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h68)
  · exact fuera (show Evita 4666 34 139920444949020 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h34)

theorem seguro4672 {y i : Nat} (hy : 2^53 ∣ y+4672) (hi : i<2^48) :
    ¬Pares (destino y i) := by
  rintro (h10|h136|h68|h34)
  · exact fuera (show Evita 4672 10 191273959515331 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h10)
  · exact fuera (show Evita 4672 136 246205176649932 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h136)
  · exact fuera (show Evita 4672 68 242629361668486 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h68)
  · exact fuera (show Evita 4672 34 45494869020199 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h34)

theorem seguro7744 {y i : Nat} (hy : 2^53 ∣ y+7744) (hi : i<2^48) :
    ¬Pares (destino y i) := by
  rintro (h10|h136|h68|h34)
  · exact fuera (show Evita 7744 10 201566794932931 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h10)
  · exact fuera (show Evita 7744 136 256498012067532 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h136)
  · exact fuera (show Evita 7744 68 252922197086086 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h68)
  · exact fuera (show Evita 7744 34 55787704437799 by decide +kernel)
      (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h34)

theorem posterior {x : Nat} (hx : x%15=11) (i : Nat) :
    destino x (i+1)%27=20 := by
  have := familia hx i
  rw [siguiente]
  omega

theorem reserva {x y t h b e m f : Nat} (hx : x%15=11)
    (ht : x+h=2^e*t) (hy : y+b=2^f*(3^m*t))
    (hc : (3≤m ∨ (2≤m ∧ h%3=1)) ∧ (2+b)%27≠0)
    (i : Nat) (hr : y%15=11) : destino y i%27≠2 := by
  cases i with
  | succ i => rw [posterior hr]; decide
  | zero =>
    rw [Dirigir.destino_cero]
    have ha : 27 ∣ 3^m*t := by
      rcases hc.1 with hm|⟨hm,hu⟩
      · exact Nat.dvd_trans (Nat.pow_dvd_pow 3 hm) (Nat.dvd_mul_right _ _)
      have h2 : 2^e%3=1 ∨ 2^e%3=2 := by
        clear ht
        induction e with
        | zero => decide
        | succ e ih => rw [Nat.pow_succ]; omega
      have hw := congrArg (· % 3) ht
      rw [Nat.mul_mod] at hw
      have hd : 3 ∣ t := by
        rcases h2 with hh|hh <;> rw [hh] at hw <;> omega
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 hm) hd
    have hb : 27 ∣ 2^f*(3^m*t) := Nat.dvd_trans ha (Nat.dvd_mul_left _ _)
    have := hc.2
    omega

theorem recuperar (ha : ∀ x, x%15=11 → x%2=0 → x%27≠2 → ¬Pares x → Acierto x)
    (x : Nat) (hx : x%15=11) (hs : Pares x) : Acierto x := by
  rcases hs with h10|h136|h68|h34
  · obtain ⟨t,ht⟩ := h10
    apply aplicar (show Cruce 10 1 53 472 55 3 1 by decide +kernel) ht (verificar (by decide +kernel) hx ht)
    intro y hy he hb hv
    apply par hy he
    intro i hi
    refine ha _ (familia hy i) (by rw [paridad,he]) ?_ ?_
    · exact reserva hx ht hv (by decide) i hy
    have hd : 2^53 ∣ y+472 := Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) hb
    have no := seguro472 hd hi
    exact no
  · obtain ⟨t,ht⟩ := h136
    apply aplicar (show Cruce 136 3 85 4666 87 2 0 by decide +kernel) ht (verificar (by decide +kernel) hx ht)
    intro y hy he hb hv
    apply par hy he
    intro i hi
    refine ha _ (familia hy i) (by rw [paridad,he]) ?_ ?_
    · exact reserva hx ht hv (by decide) i hy
    have hd : 2^53 ∣ y+4666 := Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) hb
    have no := seguro4666 hd hi
    exact no
  · obtain ⟨t,ht⟩ := h68
    apply aplicar (show Cruce 68 6 72 4672 53 16 0 by decide +kernel) ht (verificar (by decide +kernel) hx ht)
    intro y hy he hb hv
    apply par hy he
    intro i hi
    refine ha _ (familia hy i) (by rw [paridad,he]) ?_ ?_
    · exact reserva hx ht hv (by decide) i hy
    have hd : 2^53 ∣ y+4672 := Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) hb
    have no := seguro4672 hd hi
    exact no
  · obtain ⟨t,ht⟩ := h34
    apply aplicar (show Cruce 34 1 53 7744 58 2 1 by decide +kernel) ht (verificar (by decide +kernel) hx ht)
    intro y hy he hb hv
    apply par hy he
    intro i hi
    refine ha _ (familia hy i) (by rw [paridad,he]) ?_ ?_
    · exact reserva hx ht hv (by decide) i hy
    have hd : 2^53 ∣ y+7744 := Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) hb
    have no := seguro7744 hd hi
    exact no

theorem impares (hp : ∀ y, y%15=11 → y%2=0 → Junta y (destino y 1))
    (x : Nat) (hx : x%15=11) (hs : Impares x) : Acierto x := by
  rcases hs with h1|h5|h7|h17|h25|h55|h41|h61|h91
  · obtain ⟨t,ht⟩ := h1
    apply aplicar uno ht (verificar (by decide +kernel) hx ht)
    intro y hy he _ _
    exact hp y hy he
  · obtain ⟨t,ht⟩ := h5
    apply aplicar cinco ht (verificar (by decide +kernel) hx ht)
    intro y hy he _ _
    exact hp y hy he
  · obtain ⟨t,ht⟩ := h7
    apply aplicar siete ht (verificar (by decide +kernel) hx ht)
    intro y hy he _ _
    exact hp y hy he
  · obtain ⟨t,ht⟩ := h17
    apply aplicar (show Cruce 17 2 22 8992 28 2 1 by decide +kernel) ht (verificar (by decide +kernel) hx ht)
    intro y hy he _ _
    exact hp y hy he
  · obtain ⟨t,ht⟩ := h25
    apply aplicar (show Cruce 25 1 21 10870 22 5 1 by decide +kernel) ht (verificar (by decide +kernel) hx ht)
    intro y hy he _ _
    exact hp y hy he
  · obtain ⟨t,ht⟩ := h55
    apply aplicar (show Cruce 55 3 44 1198 47 1 0 by decide +kernel) ht (verificar (by decide +kernel) hx ht)
    intro y hy he _ _
    exact hp y hy he
  · obtain ⟨t,ht⟩ := h41
    apply aplicar (show Cruce 41 4 69 7738 75 1 0 by decide +kernel) ht (verificar (by decide +kernel) hx ht)
    intro y hy he _ _
    exact hp y hy he
  · obtain ⟨t,ht⟩ := h61
    apply aplicar (show Cruce 61 1 71 340 74 0 1 by decide +kernel) ht (verificar (by decide +kernel) hx ht)
    intro y hy he _ _
    exact hp y hy he
  · obtain ⟨t,ht⟩ := h91
    apply aplicar (show Cruce 91 1 70 11476 68 6 1 by decide +kernel) ht (verificar (by decide +kernel) hx ht)
    intro y hy he _ _
    exact hp y hy he

theorem trece : (∀ n, 0<n → Llega n) ↔
    ∀ x, x%15=11 → ¬Pares x → ¬Impares x → Acierto x := by
  constructor
  · intro h x hx _ _
    exact SieteRelojes.equivalencia.mp h x (by omega)
  intro h
  have he : ∀ x, x%15=11 → x%2=0 → Acierto x := by
    intro x hx hp
    by_cases hs : Pares x
    · exact recuperar (fun z hz he _ hn => h z hz hn (by unfold Impares; omega)) x hx hs
    exact h x hx hs (by unfold Impares; omega)
  have hp : ∀ y, y%15=11 → y%2=0 → Junta y (destino y 1) := by
    intro y hy hy'
    apply par hy hy'
    exact fun i _ => he _ (familia hy i) (by rw [paridad,hy'])
  apply Ramas.once.mpr
  intro k
  by_cases hr : Impares (15*k+11)
  · exact impares hp _ (by omega) hr
  by_cases hs : Pares (15*k+11)
  · exact he _ (by omega) (by unfold Pares at hs; omega)
  exact h _ (by omega) hs hr

#print axioms recuperar
#print axioms impares
#print axioms trece
end Retiro
