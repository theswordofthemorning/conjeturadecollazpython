/- Se dejan L entradas libres entre el prefijo que gasta intervalos
   y el resto. Un intervalo que corta el borde sólo se cobra una vez. -/
import IntervalosCortos
namespace Camaleonas.Intervalos
open Salidas Subespacios Finset PasoGiro
variable {n x y b r L C k t : ℕ} {I : Finset ℕ}

theorem dividir (hc : Cubre (Distinta x y) n L I) (ht : t≤n) :
    ∃ A D : Finset ℕ, A.card+D.card≤I.card ∧
      Cubre (Distinta x y) (t-L) L A ∧
      Cubre (Distinta (iterar t x) (iterar t y)) (n-t) L D := by
  let A := I.filter (·<t-L)
  let B := I.filter (fun u => ¬u<t-L)
  refine ⟨A,B.image (·-t),?_,?_,?_⟩
  · have hv : A.card+B.card=I.card := card_filter_add_card_filter_not _
    exact (Nat.add_le_add_left card_image_le _).trans hv.le
  · intro i hi he
    obtain ⟨u,hu,h1,h2⟩ := hc i (by omega) he
    exact ⟨u,mem_filter.mpr ⟨hu,by omega⟩,h1,h2⟩
  · intro i hi he
    unfold Distinta at he
    rw [←sumar,←sumar] at he
    obtain ⟨u,hu,h1,h2⟩ := hc (t+i) (by omega) he
    have hv : u ∈ B := mem_filter.mpr ⟨hu,by omega⟩
    exact ⟨u-t,mem_image_of_mem (fun v => v-t) hv,by omega,by omega⟩

theorem grupos (hp : PrefijoAncho r C) (hC : 1≤C)
    (hx : 0<x) (hy : 0<y) (hb : x<2^b) (hh : y<2^b)
    (hn : iterar n x≠iterar n y) (hL : 0<L)
    (hc : Cubre (Distinta x y) n L I) (hs : I.card<r*k) :
    n+(b+C*L) ≤ 17^k*(b+C*L) := by
  induction k generalizing n b x y I with
  | zero => simp at hs
  | succ k ih =>
    let t := 16*(b+C*L)
    have ht : L≤t := by
      have := Nat.le_mul_of_pos_left L hC
      unfold t; omega
    by_cases hl : t≤n
    · obtain ⟨A,D,ha,h1,h2⟩ := dividir hc hl
      have hd : iterar (t-L) x≠iterar (t-L) y := by
        intro e
        apply hn
        rw [←Nat.add_sub_of_le (show t-L≤n by omega),sumar,sumar,e]
      have hw : r≤A.card := by
        by_contra! hu
        have hh' := hp hx hy hb hh hd hL hu.le h1
        rw [Nat.sub_add_cancel ht] at hh'
        exact Nat.lt_irrefl t hh'
      rw [Nat.mul_succ] at hs
      have hi := ih (iterado_positivo hx t) (iterado_positivo hy t)
        (salida_bits hb t) (salida_bits hh t) (by rwa [←sumar,←sumar,Nat.add_sub_of_le hl])
        h2 (by omega)
      rw [show b+t+C*L=17*(b+C*L) by unfold t; omega] at hi
      rw [pow_succ,mul_assoc]
      unfold t at *
      omega
    · have hu := Nat.mul_le_mul_right (b+C*L)
        (Nat.pow_le_pow_right (by decide : 0<17) (show 1≤k+1 by omega))
      rw [pow_one] at hu
      omega

theorem longitud (hp : PrefijoAncho r C) (hC : 1≤C) (hr : 0<r)
    (hx : 0<x) (hy : 0<y) (hb : x<2^b) (hh : y<2^b)
    (hn : iterar n x≠iterar n y) (hL : 0<L)
    (hc : Cubre (Distinta x y) n L I) {s : ℕ} (hs : I.card≤s) :
    n ≤ 17^(s/r+1)*(b+C*L) := by
  apply le_trans (Nat.le_add_right _ _) (grupos hp hC hx hy hb hh hn hL hc ?_)
  rw [Nat.mul_succ]
  have := Nat.div_add_mod s r
  have := Nat.mod_lt s hr
  omega

#print axioms dividir
#print axioms grupos
#print axioms longitud
end Camaleonas.Intervalos
