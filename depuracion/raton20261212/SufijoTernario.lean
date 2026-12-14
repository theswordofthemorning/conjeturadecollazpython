/- Sólo hacen falta los últimos E impares de U para determinar una salida pequeña. -/
import CandidatasPerfil

namespace Camaleonas
open Salidas TresUnos FrecuenciaSesentaTres

def recorte (u : Nat) := if u=654 then 93 else if u=569 then 81 else 46
def digitos (u : Nat) := if u=654 then 26 else if u=569 then 39 else 71

theorem potencias_recorte {u q d w c b e f k : Nat} (he : Escalon u q d w c b e f)
    (hk : 2≤k) :
    2^(limite u*k)<3^(digitos u*k) ∧ 2^80<3^(digitos u*k) := by
  have hu : 2^(limite u)<3^(digitos u) := by cases he <;> decide +kernel
  have hv : 2^80<3^(digitos u*2) := by cases he <;> decide +kernel
  constructor
  · rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_lt_pow_left hu (by omega)
  exact Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hk))

theorem peso_recorte {u q d w c b e f k a y : Nat} (he : Escalon u q d w c b e f)
    (hp : Perfil u q d c b k a y) (hk : 2≤k) :
    recorte u*k≤u*k/2 ∧ digitos u*k≤peso (u*k/2-recorte u*k) (iterar (recorte u*k) y) := by
  have ha : 0<recorte u*k ∧ recorte u*k≤u*k/2 ∧ recorte u*k<u*k := by
    cases he <;> simp [recorte] <;> omega
  have hr := (cortes_de_perfil he hp).2.1 _ ha.1 ha.2.2
  have ht := hp.objetivo
  have hj := InicioTernario.peso_suma (u*k/2) (u*k-u*k/2) y
  rw [show u*k/2+(u*k-u*k/2)=u*k by omega,ht] at hj
  have hh := InicioTernario.peso_suma (recorte u*k) (u*k/2-recorte u*k) y
  rw [Nat.add_sub_of_le ha.2.1] at hh
  have hb := Dirigir.peso_le (u*k-u*k/2) (iterar (u*k/2) y)
  refine ⟨ha.2.1,?_⟩
  cases he <;> simp [recorte,digitos] at hr hh ⊢ <;> omega

theorem cerca_uno {r h : Nat} (hv : Antes r (h+80)) : iterar h r ≤ 2^80 := by
  obtain ⟨i,hi,hz⟩ := hv
  by_cases he : i≤h
  · rw [←Nat.add_sub_of_le he,sumar,hz]
    have := (ciclo_chico (h-i)).1
    omega
  have hz' : iterar (i-h) (iterar h r)=1 := by rw [←sumar,Nat.add_sub_of_le (by omega),hz]
  have hl := (Dirigir.producto (i-h) (iterar h r)).1
  rw [hz',Nat.mul_one] at hl
  exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) hl)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem salida_recorte {u q d w c b e f k a y r : Nat} (he : Escalon u q d w c b e f)
    (hk : 2≤k) (hp : Perfil u q d c b k a y) (hr : 0<r)
    (hc : 3^(w*k)*r≤2^(d*k+4*k/5)) (hu : bits (u*k/2) r=bits (u*k/2) y) :
    iterar (u*k/2) r<3^(digitos u*k) := by
  have hl := potencias_recorte he hk
  by_cases hv : Antes r (u*k/2+80)
  · exact Nat.lt_of_le_of_lt (cerca_uno hv) hl.2
  have hs := crecimiento_mitad he hp
  rw [←(contar _ _).1,←hu,(contar _ _).1] at hs
  exact Nat.lt_trans (Nat.max_lt.mp (caja_por_peso he hp.escala hr hv hs hc)).2 hl.1

def Enlaza (E : Nat) (W : Palabra) (s : Nat) : Prop :=
  (3:Int)^E ∣ (2:Int)^W.length*s-terminoAfin W

theorem salida_unica {n x E s : Nat} (hp : E≤peso n x) (hx : iterar n x<3^E)
    (hs : s<3^E) : Enlaza E (bits n x) s ↔ iterar n x=s := by
  unfold Enlaza
  rw [bits_largo]
  have he := congrArg (fun a : Nat => (a:Int)) (afin_bits n x)
  rw [(contar n x).1] at he
  simp only [Int.natCast_mul,Int.natCast_pow,Int.natCast_add,show ((2:Nat):Int)=2 by rfl,show ((3:Nat):Int)=3 by rfl] at he
  have hd : (3:Int)^E ∣ (2:Int)^n*iterar n x-terminoAfin (bits n x) := by
    rw [he,Int.add_sub_cancel]
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hp
    rw [hi,Int.pow_add,Int.mul_assoc]
    exact Int.dvd_mul_right _ _
  constructor
  · intro ht
    have hu := Int.dvd_sub hd ht
    have hf : (3:Int)^E ∣ (2:Int)^n*((iterar n x:Int)-s) := by
      rw [Int.mul_sub,show (2:Int)^n*iterar n x-(2:Int)^n*s=
        ((2:Int)^n*iterar n x-terminoAfin (bits n x))-((2:Int)^n*s-terminoAfin (bits n x)) by omega]
      exact hu
    have hm := Int.natAbs_dvd_natAbs.mpr hf
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at hm
    have ha := (Nat.Coprime.pow E n (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left hm
    have hz := Nat.eq_zero_of_dvd_of_lt ha (by omega)
    omega
  · rintro rfl
    exact hd

theorem sufijo_exacto {u q d w c b e f k a y r s : Nat} (he : Escalon u q d w c b e f)
    (hk : 2≤k) (hp : Perfil u q d c b k a y) (hr : 0<r)
    (hc : 3^(w*k)*r≤2^(d*k+4*k/5)) (hu : bits (u*k/2) r=bits (u*k/2) y)
    (hs : s<2^(limite u*k)) :
    Enlaza (digitos u*k) ((bits (u*k/2) y).drop (recorte u*k)) s ↔ iterar (u*k/2) r=s := by
  have hx := salida_recorte he hk hp hr hc hu
  have hv := Nat.lt_trans hs (potencias_recorte he hk).1
  obtain ⟨ht,hw⟩ := peso_recorte he hp hk
  let t := recorte u*k
  let n := u*k/2-t
  have hn : t+n=u*k/2 := Nat.add_sub_of_le ht
  have hd (x : Nat) : (bits (u*k/2) x).drop t=bits n (iterar t x) := by
    rw [←hn,separar]
    have h := List.drop_left (l₁:=bits t x) (l₂:=bits n (iterar t x))
    rw [bits_largo] at h
    exact h
  have heq : bits n (iterar t r)=bits n (iterar t y) := by rw [←hd,←hd,hu]
  have hf : digitos u*k≤peso n (iterar t r) := by
    rw [←(contar _ _).1,heq,(contar _ _).1]
    exact hw
  have ht' : iterar (u*k/2) r=iterar n (iterar t r) := by rw [←sumar,hn]
  rw [ht'] at hx ⊢
  rw [hd,←heq]
  exact salida_unica hf hx hv

#print axioms peso_recorte
#print axioms salida_recorte
#print axioms salida_unica
#print axioms sufijo_exacto
end Camaleonas
