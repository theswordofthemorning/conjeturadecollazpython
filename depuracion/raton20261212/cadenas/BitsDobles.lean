/- Anchos enteros redondeados. 3^41 < 2^65 se verifica con enteros. -/
import TresTramos
namespace Camaleonas.Doble
open Salidas CadenaDeCortes
variable {x n a b c B C K : ℕ}

def extra (n : ℕ) := (293*n+499)/500

theorem redondeo (n : ℕ) : 3^n ≤ 2^(n+extra n) := by
  exact (crece_ancho n).trans (Nat.pow_le_pow_right (by decide) (by unfold siguienteAncho extra; omega))

theorem bits (hx : x<2^B) (n : ℕ) : iterar n x<2^(B+extra n) := by
  have ht := (altura_desde_par n x).trans (Nat.mul_le_mul (redondeo n) (show x+1≤2^B by omega))
  rw [←Nat.pow_add,show n+extra n+B=n+(B+extra n) by omega,pow_add] at ht
  exact Nat.le_of_mul_le_mul_left ht (Nat.two_pow_pos _)

def ancho (a b B C : ℕ) := (b+extra b+3)+(B-a)+(3+(C-b))

theorem producto {p q : ℕ} {w u e : ℤ} (hw : w.natAbs≤7*3^b)
    (hu : u.natAbs≤2^(B-a)) (he : e.natAbs≤8*2^(C-b)) :
    precio (terna w u e p q b) ≤ 2^ancho a b B C := by
  have hh : w.natAbs≤2^(b+extra b+3) := by
    rw [pow_add _ _ 3,mul_comm]
    exact hw.trans (Nat.mul_le_mul (by decide) (redondeo b))
  have hi : e.natAbs≤2^(3+(C-b)) := by rw [pow_add]; exact he
  simp only [precio,terna,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,factor,Int.natAbs_neg]
  unfold ancho
  rw [pow_add,pow_add _ (b+extra b+3),mul_assoc]
  apply Nat.mul_le_mul
  · exact max_le (Nat.succ_le_of_lt (by positivity)) hh
  · exact Nat.mul_le_mul (max_le (Nat.succ_le_of_lt (by positivity)) hu)
      (max_le (Nat.succ_le_of_lt (by positivity)) hi)

theorem estimar {r : ℕ} (he : Estimacion 3 r K) (ha : a<B) (hb : b<C)
    (hC : C=B+extra (a+1)) (h : Datos a b c B C) :
    r*(b+c)≤3*(K.log2+1+40*(B+1))+r*ancho a b B C := by
  obtain ⟨p,q,w,u,e,hp,hq,hw,hu,he',hc⟩ := h
  let J := 10*(B+1)
  have hl : ancho a b B C≤J := by unfold J ancho extra at *; omega
  have ht := producto (p:=p) (q:=q) hw hu he'
  have hm : ∀ z ∈ terna w u e p q b, z.t≤J ∧ z.q≤J := by
    intro z hz
    simp only [terna,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl <;> simp only <;> unfold J extra at * <;> omega
  have hv := altura (ht.trans (Nat.pow_le_pow_right (by decide) hl)) hm
  have hi := propagar he (Nat.pow_pos (by decide : 0<12)) hc (by simp [terna]) hv
  have hh : K*12^J≤2^(K.log2+1+40*(B+1)) := by
    have hs := Nat.pow_le_pow_left (by decide : 12≤2^4) J
    rw [←Nat.pow_mul,show 4*J=40*(B+1) by unfold J; omega] at hs
    rw [pow_add]
    exact Nat.mul_le_mul Nat.lt_log2_self.le hs
  have hz := hi.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hh _) (Nat.pow_le_pow_left ht _))
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add] at hz
  have hf := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hz
  simp only [terna,List.length_cons,List.length_nil] at hf
  rw [Nat.mul_comm (ancho a b B C) r] at hf
  exact hf.trans (le_of_eq (by ring))

#print axioms redondeo
#print axioms estimar
end Camaleonas.Doble
