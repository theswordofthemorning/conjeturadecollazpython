/- Dos salidas de la clase de −472, con un descenso en la parte múltiplo de 27. -/
import EsperaOnce

namespace Retiro
open Salidas Copa SieteRelojes Banda

theorem libre316 {y i : Nat} (hy : 2^53 ∣ y+316) (hi : i<2^48) :
    ¬Pares (destino y i) ∧ ¬2^53 ∣ destino y i+472 := by
  constructor
  · rintro (h10|h136|h68|h34)
    · exact fuera (show Evita 316 10 118092095164777 by decide +kernel)
        (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h10)
    · exact fuera (show Evita 316 136 173023312299378 by decide +kernel)
        (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h136)
    · exact fuera (show Evita 316 68 169447497317932 by decide +kernel)
        (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h68)
    · exact fuera (show Evita 316 34 253787981380301 by decide +kernel)
        (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h34)
  · exact fuera (show Evita 316 472 122650458085802 by decide +kernel)
      (by decide) (by decide) hy hi

theorem libre22528 {y i : Nat} (hy : 2^53 ∣ y+22528) (hi : i<2^48) :
    ¬Pares (destino y i) ∧ ¬2^53 ∣ destino y i+472 := by
  constructor
  · rintro (h10|h136|h68|h34)
    · exact fuera (show Evita 22528 10 160470796030243 by decide +kernel)
        (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h10)
    · exact fuera (show Evita 22528 136 215402013164844 by decide +kernel)
        (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h136)
    · exact fuera (show Evita 22528 68 211826198183398 by decide +kernel)
        (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h68)
    · exact fuera (show Evita 22528 34 14691705535111 by decide +kernel)
        (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h34)
  · exact fuera (show Evita 22528 472 165029158951268 by decide +kernel)
      (by decide) (by decide) hy hi

def Fase472 (x : Nat) := 2^53 ∣ x+472

theorem pequeño {x t : Nat} (hx : x%15=11) (ht : x+472=2^53*(27*t)) :
    ∃ y, y+316=2^54*(9*t) ∧ y<x ∧ y%15=11 ∧ y%27≠2 ∧
      iterar 53 x=iterar 54 y ∧ iterar 53 (destino x 2)=iterar 54 (destino y 1) ∧
      (Junta x (destino x 2) ↔ Junta y (destino y 1)) := by
  have hn : 0<t := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.mul_zero] at ht
    omega
  obtain ⟨y,hy⟩ : ∃ y, y+316=2^54*(9*t) := by
    clear ht hx
    exact ⟨_,Nat.sub_add_cancel (by omega)⟩
  have hu : x+472=2^53*(3^1*(9*t)) := by rw [ht,Nat.pow_one,←Nat.mul_assoc 3]
  have ha := enlazar (show Coincide 316 0 54 472 0 53 1 by decide +kernel) hy hu
  have hb := enlazar (show Coincide 316 1 54 472 2 53 1 by decide +kernel) hy hu
  rw [Dirigir.destino_cero,Dirigir.destino_cero] at ha
  have hm := congrArg (· % 15) ht
  rw [Nat.mul_mod (2^53), Nat.mul_mod 27,show 2^53%15=2 by decide] at hm
  have hr := congrArg (· % 15) hy
  rw [Nat.mul_mod (2^54), Nat.mul_mod 9,show 2^54%15=4 by decide] at hr
  have hv : 9 ∣ y+316 := by rw [hy,Nat.mul_left_comm]; exact Nat.dvd_mul_right _ _
  refine ⟨y,hy,?_,?_,?_,ha.symm,hb.symm,?_⟩
  · clear hx hv hr hm
    omega
  · clear ht hy hu ha hb hv
    omega
  · clear ht hy hu ha hb hr hm
    omega
  exact Transporte.equiv (H:=54) (Or.inl
    ⟨⟨53,54,by decide,by decide,ha.symm⟩,⟨53,54,by decide,by decide,hb.symm⟩⟩)

#print axioms pequeño

theorem limpio {y : Nat} (hy : y%15=11) (he : y%2=0) (hm : y%27≠2)
    (hl : ∀ i, i<2^48 → ¬Pares (destino y i) ∧ ¬Fase472 (destino y i))
    (i : Nat) (hi : i<2^48) : Resto (destino y i) ∧ ¬Fase472 (destino y i) := by
  have ha := familia hy i
  have hb : destino y i%2=0 := (paridad y i).trans he
  have hc : destino y i%27≠2 := by
    cases i with
    | zero => rwa [Dirigir.destino_cero]
    | succ i => rw [posterior hy]; decide
  obtain ⟨hp,hf⟩ := hl i hi
  refine ⟨⟨ha,hp,?_,?_⟩,hf⟩
  · unfold Impares
    omega
  · rintro ⟨t,ht⟩
    rw [ht] at hc
    unfold Origen Transporte.fila at hc
    omega

theorem descenso472 {x t : Nat} (hx : x%15=11) (ht : x+472=2^53*(27*t))
    (h : ∀ y, y<x → Resto y → ¬Fase472 y → Junta y (destino y 1)) :
    Junta x (destino x 2) := by
  obtain ⟨y,hy,hm,ha,hb,_,_,he⟩ := pequeño hx ht
  have hd : 2^53 ∣ y+316 := by
    rw [hy]
    exact Nat.dvd_trans
      (by decide : 2^53 ∣ 2^54) (Nat.dvd_mul_right _ _)
  have hp : y%2=0 := by
    have h2 : 2 ∣ y+316 := Nat.dvd_trans (by decide : 2 ∣ 2^53) hd
    clear hd ht hy
    omega
  have hf := limpio ha hp hb (fun _ hi => libre316 hd hi) 0 (by decide)
  rw [Dirigir.destino_cero] at hf
  exact he.mpr (h y hm hf.1 hf.2)

theorem salida472 : (∀ n, 0<n → Llega n) ↔
    ∀ x, Resto x → ¬Fase472 x → Acierto x := by
  constructor
  · intro h x hx _
    exact juntas.mp h x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  intro h
  apply juntas.mpr
  intro x hx hp hi ht
  by_cases hf : Fase472 x
  case neg => exact h x ⟨hx,hp,hi,ht⟩ hf
  obtain ⟨t,hr⟩ := hf
  apply aplicar (show Cruce 472 1 53 22528 55 3 0 by decide +kernel) hr
    (verificar (by decide +kernel) hx hr)
  intro y hy he hd hv
  have hm : y%27≠2 := by
    have hw : 27 ∣ y+22528 := by rw [hv,Nat.mul_left_comm]; exact Nat.dvd_mul_right _ _
    clear hr hv hd
    omega
  have ha : 2^53 ∣ y+22528 := Nat.dvd_trans (by decide : 2^53 ∣ 2^55) hd
  apply par hy he
  intro i hj
  obtain ⟨hl,hg⟩ := limpio hy he hm (fun _ hu => libre22528 ha hu) i hj
  exact h _ hl hg

#print axioms descenso472
#print axioms salida472

theorem nuevo (n : Nat) : ∃ z, z+316=2^(56+4*n)*27 ∧ Resto z ∧ ¬Fase472 z := by
  have hp : 316<2^(56+4*n)*27 := by
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤56+4*n)
    omega
  have hm : 2^(56+4*n)*27%15=12 := by
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.mul_mod (2^56),Nat.pow_mod (2^4),
        show 2^4%15=1 by decide,Nat.one_pow]
  obtain ⟨z,hz⟩ : ∃ z, z+316=2^(56+4*n)*27 :=
    ⟨_,Nat.sub_add_cancel (Nat.le_of_lt hp)⟩
  have hd : 2^53 ∣ z+316 := by
    rw [hz]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_right _ _)
  have ha : z%15=11 := by clear hd; omega
  have he : z%2=0 := by
    have h2 : 2 ∣ z+316 := Nat.dvd_trans (by decide : 2 ∣ 2^53) hd
    clear hz hd
    omega
  have hb : z%27≠2 := by
    have h2 : 27 ∣ z+316 := by rw [hz]; exact Nat.dvd_mul_left _ _
    clear hd hz
    omega
  have hf := limpio ha he hb (fun _ hi => libre316 hd hi) 0 (by decide)
  rw [Dirigir.destino_cero] at hf
  exact ⟨z,hz,hf⟩

#print axioms nuevo
end Retiro
