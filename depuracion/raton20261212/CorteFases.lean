/- Primeras 21 posiciones y una conclusión independiente para las colas. -/
import TablaFases

namespace CadenaFases
open Copa SieteRelojes Segunda PuentesP

theorem profundo (h : Hip 9) (x : Nat) (he : 3^46∣4*x+1) :
    Junta x (destino x 1) := by
  obtain ⟨t,ht⟩ := he
  have hp : 0<t := Nat.pos_of_ne_zero (by intro hz; rw [hz,Nat.mul_zero] at ht; omega)
  have hj := TresUnos.trans (enlace_final h t hp)
    (SaltoTrece.vuelta (mas (by decide) enlace_final h t hp))
  unfold Sitio at hj
  rw [Nat.pow_succ' (n:=46),Nat.mul_assoc,←ht] at hj
  exact (CotaRama.reducir 1 x).mp hj

theorem criterio : CotaRama.Ley ↔ Hip 46 := by
  apply final (by decide)
  intro h
  apply enlace_final
  exact fun x hx hu => h x hx (fun he => hu (Nat.dvd_trans (by decide : 3^9∣3^46) he))

theorem umbral {w i : Nat} (hw : w%9≠2) :
    3^46∣4*destino (Q w) i+1 ↔ 21≤i := by
  rw [escala,show 4*Q w+1=81*(4*w+1) by unfold Q; omega,Nat.mul_left_comm,
    show 3^46=81*9^21 by decide]
  constructor
  · intro hd
    have hh := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<81) hd
    apply Nat.le_of_not_gt
    intro hi
    have ht : 9^(i+1)∣9^i*(4*w+1) :=
      Nat.dvd_trans (Nat.pow_dvd_pow 9 hi) hh
    rw [Nat.pow_succ] at ht
    have he := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) ht
    omega
  intro hi
  exact Nat.mul_dvd_mul (Nat.dvd_refl 81)
    (Nat.dvd_trans (Nat.pow_dvd_pow 9 hi) (Nat.dvd_mul_right _ _))

theorem veintiuna : CotaRama.Ley ↔
    ∀ w, w%9≠2 → ∀ i, i<21 → Banda.Acierto (destino (Q w) i) := by
  constructor
  · intro h w _ i _
    rw [Segunda.permanece]
    exact Segunda.criterio.mp h _
  intro h
  apply criterio.mpr
  intro x hx hu
  have he : x=Q (x/81) := by unfold Q; omega
  obtain ⟨w,i,hw,hk⟩ := CorteQ.desde_raiz (x/81)
  rw [hk,←Segunda.permanece] at he
  rw [he] at hu ⊢
  exact h w hw i (Nat.lt_of_not_ge (fun hi => hu ((umbral hw).mpr hi)))

#print axioms profundo
#print axioms criterio
#print axioms umbral
#print axioms veintiuna
end CadenaFases
