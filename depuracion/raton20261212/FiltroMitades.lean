/- Una división exacta del numerador centrado decide si la diferencia modular es pequeña. -/
import CajaMitades
namespace Camaleonas
open Salidas TresUnos

def denominador (h L : Nat) := 2^(h-L-1)+1

theorem impar_denominador {h L : Nat} (hl : 0<L) (hh : 2*L<h) :
    Nat.Coprime (2^h) (denominador h L) := by
  apply Nat.Coprime.pow_left
  unfold Nat.Coprime denominador
  rw [show h-L-1=h-L-2+1 by omega,Nat.pow_succ,Nat.add_comm,
    Nat.gcd_add_mul_right_right,Nat.gcd_one_right]

theorem margen_denominador {h L : Nat} (hh : 2*L<h) :
    2*(denominador h L*(2^L-1)) < 2^h ∧ 2^h < 2*(denominador h L*2^L) := by
  have hz : 0<2^L := Nat.pow_pos (by decide)
  have hs := Nat.pow_le_pow_right (by decide : 0<2) (show L≤h-L-1 by omega)
  have ha : 2^h=2*(2^(h-L-1)*2^L) := by
    rw [←Nat.pow_add,←Nat.pow_succ',show (h-L-1+L).succ=h by omega]
  have : 0<2^(h-L-1)*2^L := Nat.mul_pos (Nat.pow_pos (by decide)) hz
  unfold denominador
  rw [ha,Nat.mul_sub,Nat.mul_one,Nat.add_mul,Nat.one_mul]
  omega

theorem centro_pequeno {h L : Nat} {D : Int} (hh : 2*L<h) (hd : D.natAbs<2^L) :
    Centrado h (denominador h L*D) := by
  have ht := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (denominador h L)
    (show D.natAbs≤2^L-1 by omega))) (margen_denominador hh).1
  have ha : 2*((denominador h L:Int)*D).natAbs < ((2:Int)^h).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow]
    exact ht
  have := Int.pow_pos (m:=h) (by decide : (0:Int)<2)
  unfold Centrado
  omega

theorem filtro_exacto {h L : Nat} (hl : 0<L) (hh : 2*L<h) (D : Int) :
    (denominador h L:Int) ∣ centrar h (denominador h L*D) ↔
    (centrar h D).natAbs<2^L := by
  let m := denominador h L
  obtain ⟨hc,hz⟩ := datos_centro h (m*D)
  constructor
  · rintro ⟨z,he⟩
    change centrar h (m*D)=m*z at he
    rw [he,←Int.mul_sub] at hz
    have ha : (2:Int)^h ∣ D-z := by
      apply Int.natAbs_dvd_natAbs.mp
      have hb := Int.natAbs_dvd_natAbs.mpr hz
      rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at hb
      rw [Int.natAbs_pow]
      exact (impar_denominador hl hh).dvd_of_dvd_mul_left hb
    rw [he] at hc
    have hs : 2*(m*z.natAbs)≤2^h := by
      have ht : 2*((m:Int)*z).natAbs ≤ ((2:Int)^h).natAbs := by unfold Centrado at hc; omega
      rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at ht
      exact ht
    have ht : z.natAbs<2^L := by
      apply Nat.lt_of_not_ge
      intro hu
      exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left m hu)) hs)
        (margen_denominador hh).2
    have hb : Centrado h z := by
      have hw : 2*z.natAbs<2^h := by
        rw [show h=h-1+1 by omega,Nat.pow_succ']
        have := Nat.pow_le_pow_right (by decide : 0<2) (show L≤h-1 by omega)
        omega
      have hw' : 2*z.natAbs<((2:Int)^h).natAbs := by rw [Int.natAbs_pow]; exact hw
      have := Int.pow_pos (m:=h) (by decide : (0:Int)<2)
      unfold Centrado
      omega
    rw [←unico_centro hb ha]
    exact ht
  · intro ht
    refine ⟨centrar h D,?_⟩
    apply Eq.symm
    apply unico_centro (centro_pequeno hh ht)
    rw [←Int.mul_sub]
    exact Int.dvd_mul_of_dvd_right (datos_centro h D).2

def PasaFiltro (h L y : Nat) :=
  ∃ z : Int, Centrado h z ∧ Transportable (denominador h L) z
    (bits h y) (bits h (iterar h y)) ∧ (denominador h L:Int) ∣ z

theorem filtro_por_palabras {h L : Nat} (hl : 0<L) (hh : 2*L<h) (y : Nat) :
    PasaFiltro h L y ↔ (centrar h ((y:Int)-iterar h y)).natAbs<2^L := by
  rw [←filtro_exacto hl hh]
  constructor
  · rintro ⟨z,hc,ht,hd⟩
    rw [←(unico_variable hc).mp ht]
    exact hd
  · intro hd
    have hc := (datos_centro h (denominador h L*((y:Int)-iterar h y))).1
    exact ⟨_,hc,(unico_variable hc).mpr rfl,hd⟩

#print axioms filtro_exacto
#print axioms filtro_por_palabras
end Camaleonas
