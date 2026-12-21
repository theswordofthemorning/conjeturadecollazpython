import CasillasAbiertas
import PlazoPiloto

/- Control entre la barrera de peso y los 548 pasos de la criba. -/
namespace DescensosPadres
open Salidas Cota Reinicios Letras CasillasAbiertas
variable {r t i k j x : Nat}

theorem peso_necesario (hr : r∈Raices.padres) {f : Ficha}
    (he : ciclo r t k=some f) : umbral (16+k) ≤ f.w := by
  induction k generalizing f with
  | zero =>
    simp [ciclo] at he
    subst f
    exact (basica hr).1
  | succ k ih =>
    rw [ciclo] at he
    cases eq : ciclo r t k with
    | none => simp [eq] at he
    | some g =>
      have hb := ih eq
      rw [eq,Option.bind_some,Letras.paso] at he
      split at he
      · contradiction
      next a =>
        injection he with e
        subst f
        have h := (salto_umbral (16+k)).2
        rw [← Nat.add_assoc]
        cases b : letra r t k <;> simp [b] at a ⊢ <;> omega

theorem tumba (hr : r∈Raices.padres) (h : 16≤j)
    (hw : peso j (inicio r t)<umbral j) : ciclo r t (j-16)=none := by
  cases e : ciclo r t (j-16) with
  | none => rfl
  | some f =>
    have b := peso_necesario hr e
    rw [(ColaCeros.cota_ficha e).1,Nat.add_sub_of_le h] at b
    omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem umbrales :
    (List.range 551).all (fun j => decide (2^j ≤ 3^umbral j)) = true := by
  decide +kernel

theorem rebaja (hj : j≤550) (ha : iterar j x < x) :
    peso j x < umbral j := by
  have h : 2^j ≤ 3^umbral j :=
    of_decide_eq_true (List.all_eq_true.mp umbrales j (List.mem_range.mpr (by omega)))
  have g : 3^peso j x < 2^j :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (BasesPadres.cota j x)
      (Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos (by decide))))
  exact lt_of_not_ge fun ne => g.not_ge (h.trans (Nat.pow_le_pow_right (by decide) ne))

def corre (r t : Nat) : Nat → Option Ficha × Nat
  | 0 => (some (inicial r), iterar 16 (inicio r t))
  | j+1 =>
    let (f,y) := corre r t j
    (f.bind (fun g => Letras.paso (16+j) g (Letras.bit y)), T y)

theorem lectura (r t k : Nat) :
    corre r t k = (ciclo r t k,iterar (16+k) (inicio r t)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [corre,ih,ciclo,←Nat.add_assoc,Salidas.sumar (16+k)]
    rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem extremos :
    ciclo 415515 1523668 531 ≠ none ∧ ciclo 415515 1523668 532 = none ∧
    iterar 550 898696369947 < 898696369947 ∧
      ∀ i<550, 898696369947 ≤ iterar i 898696369947 := by
  have a : (corre 415515 1523668 531).1 ≠ none ∧
      (corre 415515 1523668 532).1 = none := by decide +kernel
  rw [lectura,lectura] at a
  exact ⟨a.1,a.2,DescensosPiloto.significado (by decide +kernel)⟩

theorem eleva (h : j≤16+k) (r t q : Nat) :
    inicio r (t+2^k*q) = inicio r t + 2^j*(2^(16+k-j)*(9*q)) := by
  rw [←Nat.mul_assoc (2^j),←Nat.pow_add,Nat.add_sub_of_le h]
  unfold inicio
  rw [show 589824=2^16*9 by decide, pow_add]
  ring

theorem sube (h : j≤16+k) (ha : iterar j (inicio r t) < inicio r t) (q : Nat) :
    iterar j (inicio r (t+2^k*q)) < inicio r (t+2^k*q) := by
  rw [eleva h]
  exact (BasesPadres.prolongar ha _).2

end DescensosPadres
#print axioms DescensosPadres.tumba
#print axioms DescensosPadres.rebaja
#print axioms DescensosPadres.extremos
