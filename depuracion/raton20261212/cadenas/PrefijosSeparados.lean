/- Dos orígenes positivos. Peso forzado, tamaño de la salida y
   acumulación de bloques a partir de una cota para R fijo. -/
import RotacionesCamaleonas
namespace Camaleonas.Subespacios
open Salidas TresUnos PasoGiro
variable {x y n b R k C : Nat}

theorem peso_positivo (hx : 0<x) (hb : x<2^b) (t : Nat) :
    t<b+2*peso t x := by
  induction t generalizing x b with
  | zero =>
    by_cases h : b=0
    · simp [h] at hb; omega
    omega
  | succ t ih =>
    have hT : 0<T x := by unfold T; split <;> omega
    rw [peso]
    by_cases he : x%2=0
    · have hu : b≠0 := by intro e; simp [e] at hb; omega
      have hw : T x<2^(b-1) := by
        rw [←Nat.sub_add_cancel (show 1≤b by omega), Nat.pow_succ] at hb
        unfold T; split <;> omega
      have := ih hT hw
      omega
    · have hw : T x<2^(b+1) := by rw [Nat.pow_succ]; unfold T; split <;> omega
      have := ih hT hw
      omega

theorem salida_bits (hb : x<2^b) (t : Nat) : iterar t x<2^(b+t) := by
  induction t generalizing x b with
  | zero => simpa [iterar] using hb
  | succ t ih =>
    have hh : T x<2^(b+1) := by rw [Nat.pow_succ]; unfold T; split <;> omega
    rw [iterar,show b+(t+1)=b+1+t by omega]
    exact ih hh

def Prefijo (R C : Nat) : Prop := ∀ {x y b n : Nat},
  0<x → 0<y → x<2^b → y<2^b → iterar n x≠iterar n y →
  desacuerdos n x y≤R → n<16*(b+C)

def CotasFijas : Prop := ∀ R : Nat, ∃ C : Nat, Prefijo R C

theorem grupos (he : Prefijo R C) (hx : 0<x) (hy : 0<y)
    (hb : x<2^b) (hc : y<2^b) (hn : iterar n x≠iterar n y)
    (hs : desacuerdos n x y<R*k) : n+(b+C) ≤ 17^k*(b+C) := by
  induction k generalizing x y n b with
  | zero => simp at hs
  | succ k ih =>
    let t := 16*(b+C)
    by_cases hl : t≤n
    · have hd : iterar t x≠iterar t y := by
        intro e
        apply hn
        rw [← Nat.add_sub_of_le hl,sumar,sumar,e]
      have hw : R≤desacuerdos t x y :=
        Nat.le_of_not_gt (fun h => Nat.lt_irrefl t (he hx hy hb hc hd (Nat.le_of_lt h)))
      have hv := desacuerdos_suma t (n-t) x y
      rw [Nat.add_sub_of_le hl] at hv
      rw [Nat.mul_succ] at hs
      have hi := ih (iterado_positivo hx t) (iterado_positivo hy t)
        (salida_bits hb t) (salida_bits hc t) (by rwa [←sumar,←sumar,Nat.add_sub_of_le hl])
        (by omega)
      rw [show b+t+C=17*(b+C) by unfold t; omega] at hi
      rw [Nat.pow_succ,Nat.mul_assoc]
      unfold t at *
      omega
    · have hp := Nat.mul_le_mul_right (b+C)
        (Nat.pow_le_pow_right (by decide : 0<17) (show 1≤k+1 by omega))
      rw [Nat.pow_one] at hp
      unfold t at hl
      omega

theorem cota_grupos (he : Prefijo R C) (hr : 0<R) (hx : 0<x) (hy : 0<y)
    (hb : x<2^b) (hc : y<2^b) (hn : iterar n x≠iterar n y)
    {s : Nat} (hs : desacuerdos n x y≤s) :
    n+(b+C) ≤ 17^(s/R+1)*(b+C) := by
  apply grupos he hx hy hb hc hn
  rw [Nat.mul_succ]
  have := Nat.div_add_mod s R
  have := Nat.mod_lt s hr
  omega

#print axioms peso_positivo
#print axioms salida_bits
#print axioms cota_grupos
end Camaleonas.Subespacios
