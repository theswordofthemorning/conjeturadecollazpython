/- El tiempo de llegada de los centros bajos se acota con el logaritmo de la altura. -/
import PlazoPotencia

namespace VerticePotencia
open Salidas TresUnos Copa PruebaM

theorem tiempo {x h : Nat} (hh : 128≤h) (hx : 0<x) (hu : x≤h)
    (he : iterar (h+h.log2) (2^h+1)=iterar (h+h.log2) (2^h+x)) :
    Hasta (13*h.log2+11) x := by
  have hs := (uno h).2
  have hl := (uno h).1
  have hi := exacto_peso (x:=1) (y:=x) (p:=0) (q:=0) (h:=h) (k:=h.log2)
    (by decide : 0<1) (by omega) (by omega)
    (by simpa only [Nat.pow_zero,Nat.mul_one,Nat.add_comm] using he)
  have := logaritmo_corto hh
  apply llegar_pronto (h:=h) (d:=5*(h.log2+1)) hx _ (by omega) (by omega)
  rw [Nat.mul_comm 5, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_trans hu (Nat.le_of_lt Nat.lt_log2_self)) _

theorem tiempo_z {n h : Nat} (hh : 128≤h) (hn : 0<n)
    (he : iterar (h+h.log2) (Z (2^(h-2)+1))=iterar (h+h.log2) (Z (2^(h-2)+n))) :
    Hasta (8*h.log2+10) (Z n) := by
  rw [subir_z (by omega),subir_z (by omega)] at he
  have hw : 0<cociente h := by
    have h1 := FijoP.fijo (k:=3) (s:=1) (by decide) 1 (h-4)
    rw [show 1+(h-4)=h-3 by omega,FijoP.residuo] at h1
    unfold cociente
    omega
  have hv : peso h (Z 1)=h/2 ∧ iterar h (Z 1)≤2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 1≤h)
    rw [hk,Nat.add_comm,peso,show T (Z 1)=1 by decide,show Z 1%2=0 by decide,(uno k).2,
      iterar,show T (Z 1)=1 by decide,(uno k).1]
    omega
  have hi := exacto_peso hw hv.2 (by omega : 1≤1+peso h (Z 1)) he
  have ha := suma_uno n
  have hp : 0<Z n := by have := Nat.pow_le_pow_right (by decide : 0<3) hn; omega
  have hd : (Z n)^5≤2^(8*n) := by
    have hu := Nat.pow_le_pow_left (show Z n≤3^n by omega) 5
    rw [←Nat.pow_mul,Nat.mul_comm n,Nat.pow_mul] at hu
    rw [Nat.pow_mul]
    exact Nat.le_trans hu (Nat.pow_le_pow_left (by decide) _)
  have := logaritmo_corto hh
  exact llegar_pronto (h:=h) hp hd (by omega) (by omega)

theorem tiempo_m {b h : Nat} (hh : 128≤h) (he : VentanaZ b h)
    {n : Nat} (hn : 0<n) (hl : n≤b) : Hasta (n+(8*h.log2+10)) (M n) := by
  obtain ⟨j,hj,hv⟩ := tiempo_z hh hn (he n hn hl)
  exact ⟨n+j,by omega,by rw [sumar,cima,hv]⟩

theorem ancho {b h : Nat} (hh : 128≤h) (he : VentanaZ b h) :
    3*b≤16*h.log2+22 := by
  by_cases hb : 0<b
  · obtain ⟨i,hi,hu⟩ := tiempo_z hh hb (he b hb (Nat.le_refl _))
    have hv := (envolvente (Nat.le_refl i) (Z b)).1
    rw [suma_uno,hu,show 1+1=2 by decide,←Nat.pow_succ] at hv
    have ht : 2^(3*b)≤2^((i+1)*2) := by
      rw [Nat.pow_mul,Nat.pow_mul]
      have hd := Nat.pow_le_pow_left hv 2
      rw [←Nat.pow_mul,Nat.mul_comm b,Nat.pow_mul] at hd
      exact Nat.le_trans (Nat.pow_le_pow_left (by decide) _) hd
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ht
    omega
  omega

#print axioms tiempo
#print axioms tiempo_z
#print axioms tiempo_m
#print axioms ancho
end VerticePotencia
