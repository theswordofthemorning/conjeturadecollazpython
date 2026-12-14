/- Descenso del primer enlace que atraviesa cada clase binaria. -/
import TreceFases

namespace Retiro
open Salidas Copa TresUnos SieteRelojes Banda Transporte

def Origen (t : Nat) := fila (4076733+3^15*t)
def Menor (t : Nat) := fila (2383325+2^23*t)
def Ternaria (x : Nat) := ∃ t, x=Origen t

theorem veintitres (t : Nat) :
    iterar 23 (Menor t)=Origen t ∧
    iterar 23 (destino (Menor t) 1)=destino (Origen t) 1 := by
  have ha := trasladar 23 35749886 (15*t)
  have hb := trasladar 23 321748976 (135*t)
  rw [show iterar 23 35749886=61151006 by decide +kernel,
      show peso 23 35749886=15 by decide +kernel] at ha
  rw [show iterar 23 321748976=550359056 by decide +kernel,
      show peso 23 321748976=15 by decide +kernel] at hb
  rw [siguiente,Dirigir.destino_cero,siguiente,Dirigir.destino_cero]
  unfold Origen Menor fila
  rw [show 15*(2383325+2^23*t)+11=35749886+2^23*(15*t) by omega,ha,
      show 9*(35749886+2^23*(15*t))+2=321748976+2^23*(135*t) by omega,hb]
  constructor <;> omega

theorem primero23 (t : Nat) : Junta (Origen t) (destino (Origen t) 1) ↔
    Junta (Menor t) (destino (Menor t) 1) := by
  obtain ⟨ha,hb⟩ := veintitres t
  exact Transporte.equiv (H:=23) (Or.inl
    ⟨⟨0,23,by decide,by decide,ha.symm⟩,⟨0,23,by decide,by decide,hb.symm⟩⟩)

theorem juntas : (∀ n, 0<n → Llega n) ↔
    ∀ x, x%15=11 → ¬Pares x → ¬Impares x → ¬Ternaria x → Acierto x := by
  constructor
  · intro h x hx _ _ _
    exact SieteRelojes.equivalencia.mp h x (by omega)
  intro h
  have ha : ∀ x, x%15=11 → x%2=0 → x%27≠2 → ¬Pares x → Acierto x := by
    intro x hx he hr hp
    apply h x hx hp (by unfold Impares; omega)
    rintro ⟨t,rfl⟩
    unfold Origen fila at hr
    omega
  have hh : ∀ x, x%15=11 → x%2=0 → x%27≠2 → Acierto x := by
    intro x hx he hr
    by_cases hp : Pares x
    · exact recuperar ha x hx hp
    exact ha x hx he hr hp
  have resolver : ∀ x, Ternaria x → Acierto x := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      rintro ⟨t,rfl⟩
      have hy : Menor t%15=11 := by unfold Menor fila; omega
      have he : Menor t%2=0 := by unfold Menor fila; omega
      refine ⟨1,by decide,by decide,(primero23 t).mpr (par hy he ?_)⟩
      intro i _
      cases i with
      | succ i =>
        exact hh _ (familia hy _) (by rw [paridad,he]) (by rw [posterior hy]; decide)
      | zero =>
        rw [Dirigir.destino_cero]
        by_cases ht : Ternaria (Menor t)
        · exact ih _ (by unfold Menor Origen fila; omega) ht
        by_cases hp : Pares (Menor t)
        · exact recuperar ha _ hy hp
        exact h _ hy hp (by unfold Impares; omega) ht
  apply trece.mpr
  intro x hx hp hi
  by_cases ht : Ternaria x
  · exact resolver x ht
  exact h x hx hp hi ht

#print axioms veintitres
#print axioms primero23
#print axioms juntas

def E (k : Nat) := 5960299*k+6281889
def Paso (k r : Nat) := ∃ t, k=4076733+3^15*t ∧ r=2383325+2^23*t

def Descensos : Nat → Nat → Prop
  | 0,_ => True
  | d+1,k => ∃ r, Paso k r ∧ Descensos d r

theorem cambio {k r : Nat} (h : Paso k r) : 2^23*E k=3^15*E r := by
  obtain ⟨t,rfl,rfl⟩ := h
  unfold E
  omega

theorem cancelar_tres (d a b : Nat) (ho : a%3≠0) (h : 3^d ∣ a*b) : 3^d ∣ b := by
  induction d generalizing b with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ'] at h
    obtain ⟨v,hv⟩ := h
    have he : a*b%3=0 := by rw [hv,Nat.mul_assoc]; omega
    rw [Nat.mul_mod] at he
    have hb : b=3*(b/3) := by
      rcases (show a%3=1 ∨ a%3=2 by omega) with hh|hh <;> rw [hh] at he <;> omega
    rw [hb,Nat.mul_left_comm a 3,Nat.mul_assoc] at hv
    obtain ⟨z,hz⟩ := ih (b/3) ⟨v,by omega⟩
    exact ⟨z,by rw [Nat.pow_succ', Nat.mul_assoc,←hz]; omega⟩

theorem entrada {k : Nat} (h : 3^15 ∣ E k) : ∃ r, Paso k r := by
  have ha : 3^15 ∣ E 4076733 := by decide
  have lejos (u v : Nat) (hu : 3^15 ∣ E u) (hv : 3^15 ∣ E v) : 3^15 ∣ u-v := by
    have ht := Nat.dvd_sub hu hv
    unfold E at ht
    rw [Nat.add_sub_add_right,← Nat.mul_sub] at ht
    exact cancelar_tres _ _ _ (by decide) ht
  have hk : 4076733≤k := by
    have hz := Nat.dvd_iff_mod_eq_zero.mp (lejos 4076733 k ha h)
    rw [Nat.mod_eq_of_lt (by omega)] at hz
    omega
  obtain ⟨v,hv⟩ := lejos k 4076733 h ha
  exact ⟨2383325+2^23*v,v,by omega,rfl⟩

theorem profundidad (d k : Nat) : Descensos d k ↔ 3^(15*d) ∣ E k := by
  induction d generalizing k with
  | zero => simp [Descensos]
  | succ d ih =>
    rw [Descensos,Nat.mul_succ,Nat.add_comm (15*d),Nat.pow_add]
    constructor
    · rintro ⟨r,h,g⟩
      obtain ⟨m,hm⟩ := (ih r).mp g
      rw [←Nat.pow_add]
      apply cancelar_tres _ (2^23) _ (by decide)
      rw [Nat.pow_add,cambio h,hm,←Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    · rintro ⟨m,hm⟩
      rw [Nat.mul_assoc] at hm
      obtain ⟨r,hr⟩ := entrada (k:=k) ⟨_,hm⟩
      have ht := cambio hr
      rw [hm,Nat.mul_left_comm (2^23) (3^15),Nat.mul_left_comm (2^23) (3^(15*d))] at ht
      exact ⟨r,hr,(ih r).mpr ⟨2^23*m,by omega⟩⟩

#print axioms cambio
#print axioms profundidad
end Retiro
