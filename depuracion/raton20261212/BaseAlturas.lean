/- La reducción de altura funciona dentro del criterio de siete opciones. -/
import ReducirAltura

namespace Alturas
open Salidas Copa SieteRelojes Retiro Banda

def Queda (x : Nat) := Resto x ∧ ¬Fase472 x ∧ ¬2^55 ∣ x+16 ∧ ¬2^75 ∣ x+316

theorem sin_retorno {b y i : Nat} (hb : 0<b)
    (hy : 2^53 ∣ y+b) (hi : i<2^48)
    (hs : 2^53 ∣ destino y i+b) : i=0 := by
  have he : 9^i*(4*b-1)%2^55=(4*b-1)%2^55 := by
    have ha := escala y i
    have hm := congrArg (9^i * ·) (show 4*y+1+(4*b-1)=4*(y+b) by omega)
    rw [Nat.mul_add, ← ha, Nat.mul_left_comm _ 4] at hm
    obtain ⟨t,ht⟩ := hy
    rw [ht,Nat.mul_left_comm _ (2^53)] at hm
    omega
  have hv : 2^51 ∣ 2^55 := by decide
  apply unicos (w:=4*b-1) (k:=48) (by omega) hi (by decide)
  rw [Nat.pow_zero,Nat.one_mul,←Nat.mod_mod_of_dvd _ hv,he,Nat.mod_mod_of_dvd _ hv]

theorem libre16 {y i : Nat} (hy : 2^53 ∣ y+16) (hi : i<2^48) :
    ¬Pares (destino y i) ∧ ¬Fase472 (destino y i) := by
  constructor
  · rintro (h10|h136|h68|h34)
    · exact fuera (show Evita 16 10 116504211600075 by decide +kernel)
        (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h10)
    · exact fuera (show Evita 16 136 171435428734676 by decide +kernel)
        (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h136)
    · exact fuera (show Evita 16 68 167859613753230 by decide +kernel)
        (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h68)
    · exact fuera (show Evita 16 34 252200097815599 by decide +kernel)
        (by decide) (by decide) hy hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) h34)
  · exact fuera (show Evita 16 472 121062574521100 by decide +kernel)
      (by decide) (by decide) hy hi

theorem base16 (h : ∀ x, Queda x → Acierto x) : Base 16 55 := by
  intro y hy hm hd hn
  have he : y%2=0 := by
    have h2 : 2 ∣ y+16 := Nat.dvd_trans (by decide : 2 ∣ 2^53) hd
    clear hd hn
    omega
  apply par hy he
  intro i hi
  obtain ⟨hr,hf⟩ := limpio hy he hm (fun _ h' => libre16 hd h') i hi
  refine h _ ⟨hr,hf,?_,?_⟩
  · intro hs
    have hi0 := sin_retorno (by decide : 0<16) hd hi
      (Nat.dvd_trans (by decide : 2^53 ∣ 2^55) hs)
    rw [hi0,Dirigir.destino_cero] at hs
    exact hn hs
  · intro hs
    exact fuera (show Evita 16 316 279887093145954 by decide +kernel)
      (by decide) (by decide) hd hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) hs)

theorem base316 (h : ∀ x, Queda x → Acierto x) : Base 316 75 := by
  intro y hy hm hd hn
  have he : y%2=0 := by
    have h2 : 2 ∣ y+316 := Nat.dvd_trans (by decide : 2 ∣ 2^53) hd
    clear hd hn
    omega
  apply par hy he
  intro i hi
  obtain ⟨hr,hf⟩ := limpio hy he hm (fun _ h' => libre316 hd h') i hi
  refine h _ ⟨hr,hf,?_,?_⟩
  · intro hs
    exact fuera (show Evita 316 16 1587883564702 by decide +kernel)
      (by decide) (by decide) hd hi (Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide)) hs)
  · intro hs
    have hi0 := sin_retorno (by decide : 0<316) hd hi
      (Nat.dvd_trans (by decide : 2^53 ∣ 2^75) hs)
    rw [hi0,Dirigir.destino_cero] at hs
    exact hn hs

theorem equivalencia : (∀ n, 0<n → Llega n) ↔ ∀ x, Queda x → Acierto x := by
  constructor
  · intro h x hx
    exact salida472.mp h _ hx.1 hx.2.1
  intro h
  apply salida472.mpr
  intro x hr hf
  by_cases hu : 2^55 ∣ x+16
  · exact ⟨1,by decide,by decide,completo16 (base16 h) x hr.1 hu⟩
  by_cases hv : 2^75 ∣ x+316
  · exact ⟨1,by decide,by decide,completo316 (base16 h) (base316 h) x hr.1 hv⟩
  exact h x ⟨hr,hf,hu,hv⟩

#print axioms sin_retorno
#print axioms base16
#print axioms base316
#print axioms equivalencia
end Alturas
