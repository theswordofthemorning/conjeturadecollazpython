/- Agrupación sin elegir de antemano cuántas diferencias habrá en total. -/
import PresupuestoMovil
namespace Camaleonas.Movil
open Salidas CadenaDeCortes
variable {x s k n d b R K : ℕ}

theorem bits_salida (hb : x<2^b) (l : ℕ) : iterar l x < 2^(b+l) := by
  induction l generalizing x b with
  | zero => simpa [iterar] using hb
  | succ l ih =>
    have hh : T x<2^(b+1) := by rw [pow_succ]; unfold T; split <;> omega
    rw [iterar,show b+(l+1)=b+1+l by omega]
    exact ih hh

theorem distancia_suma (i j d x : ℕ) :
    distancia d (i+j) x=distancia d i x+distancia d j (iterar i x) := by
  unfold distancia
  rw [desacuerdos_suma,←sumar d,add_comm d,sumar i d]

theorem separar {t : ℕ} (hl : t≤n) (hn : iterar n x≠iterar n (iterar d x)) :
    iterar t x≠iterar t (iterar d x) ∧
    iterar (n-t) (iterar t x) ≠ iterar (n-t) (iterar d (iterar t x)) := by
  constructor
  · intro he
    apply hn
    rw [← Nat.add_sub_of_le hl,sumar,sumar,he]
  · rw [←sumar t d,add_comm t d,sumar d t,←sumar,←sumar t,Nat.add_sub_of_le hl]
    exact hn

theorem acumular (he : Estimacion R (8*R) K) (hd : 0<d) (hb : x<2^b)
    (hn : iterar n x≠iterar n (iterar d x)) (hs : distancia d n x<R*k) :
    n+(b+margen d R K) ≤ 3^k*(b+margen d R K) := by
  induction k generalizing b n x with
  | zero => simp at hs
  | succ k ih =>
    let t := 2*(b+margen d R K)
    by_cases hl : t≤n
    · obtain ⟨ht,hu⟩ := separar hl hn
      have hw : R≤distancia d t x :=
        le_of_not_gt (fun h => lt_irrefl t (grupo he hd hb ht h))
      have hv := distancia_suma t (n-t) d x
      rw [Nat.add_sub_of_le hl] at hv
      rw [Nat.mul_succ] at hs
      have hi := ih (bits_salida hb t) hu (by omega)
      rw [show b+t+margen d R K=3*(b+margen d R K) by unfold t; omega] at hi
      rw [pow_succ,mul_assoc]
      unfold t at *
      omega
    · have hp := Nat.mul_le_mul_right (b+margen d R K)
        (Nat.pow_le_pow_right (by decide : 0<3) (show 1≤k+1 by omega))
      rw [pow_one] at hp
      unfold t at hl
      omega

theorem longitud (he : Estimacion R (8*R) K) (hr : 0<R) (hd : 0<d) (hb : x<2^b)
    (hn : iterar n x≠iterar n (iterar d x)) (hs : distancia d n x≤s) :
    n+(b+margen d R K) ≤ 3^(s/R+1)*(b+margen d R K) := by
  apply acumular he hd hb hn
  rw [Nat.mul_succ]
  have := Nat.div_add_mod s R
  have := Nat.mod_lt s hr
  omega

#check longitud
#print axioms longitud
end Camaleonas.Movil
