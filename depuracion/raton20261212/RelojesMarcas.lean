/- Cualquier índice anterior, sin cota inferior para el menor de los dos. -/
import NuevasMarcas

namespace Extensiones
open Salidas TresUnos Copa SieteRelojes PlazoRama PodaM PruebaM

def mayor (m t b : Nat) := 3^(2*b+peso t (U b))*2^(m-t)

theorem margen_marca {t m : Nat} (ht : t≤m) (b : Nat) :
    mayor m t b ≤ 8*(2^m*iterar t (U b))+3^m ∧
    8*(2^m*iterar t (U b)) < mayor m t b + 8*3^m := by
  obtain ⟨hl,hu⟩ := PlazoRama.margen t (U b)
  have hh : 3^t*2^(m-t)≤3^m := by
    have h := Nat.mul_le_mul_left (3^t) (Nat.pow_le_pow_left (by decide : 2≤3) (m-t))
    rwa [←Nat.pow_add,Nat.add_sub_of_le ht] at h
  have hp := Nat.le_trans (Nat.mul_le_mul_right (2^(m-t))
    (Nat.pow_le_pow_right (by decide : 0<3) (peso_le t (U b)))) hh
  have h1 := Nat.mul_le_mul_right (2^(m-t)) hl
  have h2 := Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos (m-t))
  rw [Nat.mul_right_comm _ (U b),Nat.mul_right_comm (2^t),←Nat.pow_add,Nat.add_sub_of_le ht] at h1
  rw [Nat.add_mul,Nat.mul_right_comm _ (U b),Nat.mul_right_comm (2^t),←Nat.pow_add,
    Nat.add_sub_of_le ht] at h2
  unfold mayor
  rw [Nat.pow_add,Nat.pow_mul,show 3^2=9 by decide,←nueve,
      Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 8,Nat.mul_comm (U b)]
  omega

theorem exponente_grande {t m i : Nat} (ht : t≤m)
    (hx : 11*6^m≤8*(2^m*iterar t (U i))) : m+2≤2*i+peso t (U i) := by
  apply Classical.byContradiction
  intro ha
  have hu := (margen_marca ht i).2
  have h := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0<3) (show 2*i+peso t (U i)≤m+1 by omega))
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le m t))
  rw [Nat.pow_succ',Nat.mul_assoc,←Nat.mul_pow,show 3*2=6 by decide] at h
  have he := Nat.pow_le_pow_left (by decide : 3≤6) m
  unfold mayor at hu
  omega

theorem separar_nueve {a b x e : Nat} (ha : 9*e ∣ a) (hb : 9*e ∣ b)
    (hl : a≤x+e ∧ x<a+8*e) (hr : b≤x+e ∧ x<b+8*e) : a=b := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  rcases Nat.lt_trichotomy u v with h|h|h
  · have := Nat.mul_le_mul_left (9*e) (show u+1≤v by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  · rw [h]
  have := Nat.mul_le_mul_left (9*e) (show v+1≤u by omega)
  rw [Nat.mul_add,Nat.mul_one] at this
  omega

theorem forzar_relojes {m i b t u : Nat} (ht : t≤m) (hu : u≤m)
    (hb : 12*6^m≤9^b) (he : iterar t (U i)=iterar u (U b)) :
    t=u ∧ marca m i=marca m b := by
  have h9 : 9^b≤mayor m u b := by
    unfold mayor
    rw [Nat.pow_add,Nat.pow_mul,show 3^2=9 by decide,Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _))
  have h1 := margen_marca ht i
  have h2 := margen_marca hu b
  have hx : 11*6^m≤8*(2^m*iterar u (U b)) := by
    have := Nat.pow_le_pow_left (by decide : 3≤6) m
    omega
  have hd {v j : Nat} (hv : v≤m) (hh : 11*6^m≤8*(2^m*iterar v (U j))) :
      9*3^m ∣ mayor m v j := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (exponente_grande hv hh)
    unfold mayor
    rw [hd,Nat.pow_add,Nat.pow_add,Nat.mul_comm (3^m),Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hl := hd ht (by rwa [he] : 11*6^m≤8*(2^m*iterar t (U i)))
  rw [he] at h1
  have hq := separar_nueve hl (hd hu hx) h1 h2
  unfold mayor at hq
  have hy := NucleoPositivo.separar_potencias hq
  have hj : t=u := by omega
  subst u
  have hs := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hq
  have hw := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq hs)
  have hz := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq hs.symm)
  exact ⟨rfl,conservar ht (by simp only [marca,Prod.mk.injEq]; exact ⟨he,by omega⟩)⟩

#print axioms margen_marca
#print axioms exponente_grande
#print axioms separar_nueve
#print axioms forzar_relojes
end Extensiones
