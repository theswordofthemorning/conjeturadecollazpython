/- Primer salto en los prefijos de −316 y −16. La altura puede bajar
   mientras el representante aumenta de tamaño. -/
import Salida472

namespace Alturas
open Salidas Copa SieteRelojes Retiro TresUnos SaltoTrece

def Primero (x : Nat) := Junta x (destino x 1)

theorem tramo {x y a b : Nat} (ha : Junta x a) (hb : Junta y b) :
    Junta x y ↔ Junta a b :=
  ⟨fun g => TresUnos.trans (vuelta ha) (TresUnos.trans g hb),
    fun g => TresUnos.trans ha (TresUnos.trans g (vuelta hb))⟩

/- Dos primeros saltos de menor tamaño bastan para el primero de x. -/
theorem dos {t x y z : Nat} (hx : x+316=2^50*t)
    (hy : y+16=2^43*(3*t)) (hz : z+145=2^49*t) :
    iterar 50 x=iterar 43 y ∧ iterar 43 (destino y 1)=iterar 49 z ∧
    iterar 49 (destino z 1)=iterar 50 (destino x 1) := by
  have ha := enlazar (show Coincide 316 0 50 16 0 43 1 by decide +kernel) hx hy
  have hb := enlazar (show Coincide 145 0 49 16 1 43 1 by decide +kernel) hz hy
  have hc := enlazar (show Coincide 145 1 49 316 1 50 0 by decide +kernel) hz
    (by simpa using hx)
  rw [Dirigir.destino_cero,Dirigir.destino_cero] at ha
  rw [Dirigir.destino_cero] at hb
  exact ⟨ha,hb.symm,hc⟩

theorem encadenar {t x y z : Nat} (hx : x+316=2^50*t)
    (hy : y+16=2^43*(3*t)) (hz : z+145=2^49*t)
    (h : Primero y) : Primero x ↔ Primero z := by
  obtain ⟨ha,hb,hc⟩ := dos hx hy hz
  exact tramo (TresUnos.trans ⟨50,43,ha⟩ (TresUnos.trans h ⟨43,49,hb⟩)) ⟨50,49,hc.symm⟩

theorem dieciseis {t x y : Nat} (hx : x+16=2^17*t)
    (hy : y+16=2^15*(9*t)) : Primero x ↔ Primero y :=
  transferir (show Cruce 16 1 17 16 15 2 0 by decide +kernel) hx hy

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem vuelta22 {x y u v t : Nat} (hx : x+316=2^61*t)
    (hu : u+16=2^52*(27*t)) (hv : v+16=2^48*(27*t))
    (hy : y+316=2^39*(3^14*t)) :
    iterar 61 x=iterar 52 u ∧
    iterar 52 (destino u 1)=iterar 48 v ∧
    iterar 48 (destino v 1)=iterar 39 y ∧
    iterar 61 (destino x 1)=iterar 39 (destino y 1) := by
  have ha := enlazar (show Coincide 316 0 61 16 0 52 3 by decide +kernel) hx hu
  have hb := enlazar (show Coincide 16 1 52 16 0 48 0 by decide +kernel) hu
    (by simpa using hv)
  have hc := enlazar (show Coincide 16 1 48 316 0 39 11 by decide +kernel) hv
    (by rw [hy,←Nat.mul_assoc (3^11)])
  have hd := enlazar (show Coincide 316 1 61 316 1 39 14 by decide +kernel) hx hy
  rw [Dirigir.destino_cero,Dirigir.destino_cero] at ha
  rw [Dirigir.destino_cero] at hb hc
  exact ⟨ha,hb,hc,hd⟩

theorem reducir {x y u v t : Nat} (hx : x+316=2^61*t)
    (hu : u+16=2^52*(27*t)) (hv : v+16=2^48*(27*t))
    (hy : y+316=2^39*(3^14*t)) (pu : Primero u) (pv : Primero v) :
    Primero x ↔ Primero y := by
  obtain ⟨ha,hb,hc,hd⟩ := vuelta22 hx hu hv hy
  exact tramo (TresUnos.trans ⟨61,52,ha⟩ (TresUnos.trans pu (TresUnos.trans ⟨52,48,hb⟩ (TresUnos.trans pv ⟨48,39,hc⟩))))
    ⟨61,39,hd⟩

#print axioms dos
#print axioms dieciseis
#print axioms vuelta22
#print axioms reducir

def Resto15 (a b e f c : Nat) :=
  ∀ r : Fin 15, 2^e*r.val%15=(11+a)%15 → 2^f*c*r.val%15=(11+b)%15

instance (a b e f c : Nat) : Decidable (Resto15 a b e f c) := by
  unfold Resto15
  infer_instance

theorem nace {x a b e f c t : Nat} (hp : x%15=11) (hx : x+a=2^e*t)
    (hc : b<2^f*c) (hr : Resto15 a b e f c) :
    ∃ y, y+b=2^f*(c*t) ∧ y%15=11 := by
  have hn : 0<t := Nat.pos_of_ne_zero (by intro he; rw [he,Nat.mul_zero] at hx; omega)
  have hl := Nat.lt_of_lt_of_le hc (Nat.le_mul_of_pos_right (2^f*c) hn)
  rw [Nat.mul_assoc] at hl
  obtain ⟨y,hy⟩ : ∃ y, y+b=2^f*(c*t) := ⟨_,Nat.sub_add_cancel (Nat.le_of_lt hl)⟩
  have hi := hr ⟨t%15,by omega⟩ (by
    change 2^e*(t%15)%15=(11+a)%15
    rw [Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,←hx]; omega)
  change 2^f*c*(t%15)%15=(11+b)%15 at hi
  rw [Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,Nat.mul_assoc (2^f),←hy] at hi
  exact ⟨y,hy,by omega⟩

theorem menores {x t : Nat} (hp : x%15=11) (hx : x+316=2^50*t) :
    ∃ y z, y%15=11 ∧ z%15=11 ∧ y<z ∧ z<x ∧ y+16=2^43*(3*t) ∧ z+145=2^49*t ∧
      (Primero y → (Primero x ↔ Primero z)) := by
  obtain ⟨y,hy,ha⟩ := nace (b:=16) (f:=43) (c:=3) hp hx (by decide) (by decide)
  obtain ⟨z,hz,hb⟩ := nace (b:=145) (f:=49) (c:=1) hp hx (by decide) (by decide)
  rw [Nat.one_mul] at hz
  refine ⟨y,z,ha,hb,?_,?_,hy,hz,encadenar hx hy hz⟩ <;> clear hp ha hb <;> omega

#print axioms menores

def Base (b f : Nat) :=
  ∀ x, x%15=11 → x%27≠2 → 2^53 ∣ x+b → ¬2^f ∣ x+b → Primero x

theorem baja16 {x t : Nat} (hp : x%15=11) (hx : x+16=2^55*t) :
    ∃ y, y%15=11 ∧ y%27≠2 ∧ 2^53 ∣ y+16 ∧ 9*(x+16)=4*(y+16) ∧
      (Primero x ↔ Primero y) := by
  obtain ⟨y,hy,ha⟩ := nace (b:=16) (f:=53) (c:=9) hp hx (by decide) (by decide)
  have hi : 9*(x+16)=4*(y+16) := by rw [hx,hy]; clear hp hx ha hy; omega
  have hs : y%27≠2 := by clear hx hy ha; omega
  have hu : x+16=2^17*(2^38*t) := by rw [hx]; clear hp hx ha hy hi hs; omega
  have hv : y+16=2^15*(9*(2^38*t)) := by rw [hy]; clear hp hx ha hy hi hs hu; omega
  exact ⟨y,ha,hs,⟨_,hy⟩,hi,dieciseis hu hv⟩

theorem completo16 (h : Base 16 55) (x : Nat) (hp : x%15=11) (hx : 2^55 ∣ x+16) :
    Primero x := by
  suffices aux : ∀ n y, y%15=11 → 2^55 ∣ y+16 → ¬2^n ∣ y+16 → Primero y by
    exact aux (x+16) x hp hx (Nat.not_dvd_of_pos_of_lt (by clear hp hx; omega) Nat.lt_two_pow_self)
  intro n
  induction n with
  | zero => intro y _ _ he; exact False.elim (he (by simp))
  | succ n ih =>
    rintro y ha ⟨t,ht⟩ he
    obtain ⟨z,hz,hr,hd,hc,hp'⟩ := baja16 ha ht
    apply hp'.mpr
    by_cases hf : 2^55 ∣ z+16
    · apply ih z hz hf
      intro hh
      apply he
      apply Transporte.cancelar_impar _ 9 _ (by decide)
      rw [hc,Nat.pow_succ']
      exact Nat.mul_dvd_mul (by decide) hh
    exact h z hz hr hd hf

#print axioms completo16

theorem baja316 (h : Base 16 55) {x t : Nat} (hp : x%15=11)
    (hx : x+316=2^75*t) :
    ∃ y, y%15=11 ∧ y%27≠2 ∧ 2^53 ∣ y+316 ∧
      3^14*(x+316)=2^22*(y+316) ∧ (Primero x ↔ Primero y) := by
  have he : x+316=2^61*(2^14*t) := by rw [hx,←Nat.mul_assoc,←Nat.pow_add]
  obtain ⟨y,hy,ha⟩ := nace (b:=316) (f:=39) (c:=3^14) hp he (by decide) (by decide)
  obtain ⟨u,hu,hb⟩ := nace (b:=16) (f:=52) (c:=27) hp he (by decide) (by decide)
  obtain ⟨v,hv,hc⟩ := nace (b:=16) (f:=48) (c:=27) hp he (by decide) (by decide)
  have pu : Primero u := by
    apply completo16 h u hb
    rw [hu,Nat.mul_left_comm 27,←Nat.mul_assoc,←Nat.pow_add]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) (Nat.dvd_mul_right _ _)
  have pv : Primero v := by
    apply completo16 h v hc
    rw [hv,Nat.mul_left_comm 27,←Nat.mul_assoc,←Nat.pow_add]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) (Nat.dvd_mul_right _ _)
  have hi := reducir he hu hv hy pu pv
  clear h hp he hu hv hb hc pu pv
  rw [Nat.mul_left_comm (3^14),←Nat.mul_assoc,←Nat.pow_add] at hy
  have hd : 27 ∣ y+316 := by
    rw [hy,Nat.mul_left_comm]
    exact Nat.dvd_trans (by decide : 27 ∣ 3^14) (Nat.dvd_mul_right _ _)
  refine ⟨y,ha,?_,⟨_,hy⟩,?_,hi⟩
  · clear hy hx
    omega
  rw [hx,hy,Nat.mul_left_comm (3^14),←Nat.mul_assoc (2^22),←Nat.pow_add]

theorem completo316 (h : Base 16 55) (g : Base 316 75)
    (x : Nat) (hp : x%15=11) (hx : 2^75 ∣ x+316) : Primero x := by
  suffices aux : ∀ n y, y%15=11 → 2^75 ∣ y+316 → ¬2^n ∣ y+316 → Primero y by
    exact aux (x+316) x hp hx (Nat.not_dvd_of_pos_of_lt
      (by clear hp hx; omega) Nat.lt_two_pow_self)
  intro n
  induction n with
  | zero => intro y _ _ he; exact False.elim (he (by simp))
  | succ n ih =>
    rintro y ha ⟨t,ht⟩ he
    obtain ⟨z,hz,hr,hd,hc,hp'⟩ := baja316 h ha ht
    apply hp'.mpr
    by_cases hf : 2^75 ∣ z+316
    · apply ih z hz hf
      intro hh
      apply he
      apply Transporte.cancelar_impar _ (3^14) _ (by decide)
      rw [hc,Nat.pow_succ']
      exact Nat.mul_dvd_mul (by decide) hh
    exact g z hz hr hd hf

#print axioms baja316
#print axioms completo316
end Alturas
