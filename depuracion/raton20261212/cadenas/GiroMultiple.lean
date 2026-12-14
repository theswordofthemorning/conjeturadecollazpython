/- Coste de repetir el giro y de invertir su sentido. -/
import GruposMoviles
import DesplazamientoUno
namespace Camaleonas.Movil
open Salidas
variable {n x h t k d s : ℕ}

theorem triangular (n x y z : ℕ) :
    desacuerdos n x z≤desacuerdos n x y+desacuerdos n y z := by
  induction n generalizing x y z with
  | zero => simp [desacuerdos,ventajas]
  | succ n ih =>
    have hi := ih (T x) (T y) (T z)
    have h1 (u v : ℕ) : desacuerdos (n+1) u v=
        (if u%2=v%2 then 0 else 1)+desacuerdos n (T u) (T v) := by
      unfold desacuerdos
      rw [ventajas,ventajas]
      unfold ventaja
      split_ifs <;> omega
    rw [h1,h1,h1]
    split_ifs <;> omega

theorem multiple (hr : Rotacion n x (iterar h x)) (t : ℕ) :
    distancia (t*h) n x ≤ t*distancia h n x := by
  induction t with
  | zero =>
    have hz (u v : ℕ) : ventajas u v v=0 := by
      induction u generalizing v with
      | zero => rfl
      | succ u ih => rw [ventajas,ih]; unfold ventaja; split <;> omega
    simp [distancia,iterar,desacuerdos,hz]
  | succ t ih =>
    have hh := (girar_sin_tope hr (t*h)).2
    have hi := triangular n x (iterar (t*h) x) (iterar (t*h) (iterar h x))
    rw [hh,←sumar h,add_comm h] at hi
    rw [Nat.succ_mul,Nat.succ_mul]
    exact hi.trans (Nat.add_le_add_right ih _)

theorem acortar {A : ℕ} (hc : CicloPropio n x) (hr : Rotacion n x (iterar h x))
    (ha : CercaMultiplo n h t k A) (hd : ¬ n ∣ t*h) :
    ∃ d, 0<d ∧ d<A ∧ distancia d n x ≤ t*distancia h n x := by
  have hm : iterar (k*n) x=x := by rw [mul_comm]; exact PasoGiro.vueltas hr.vuelta k
  have hv := multiple hr t
  have hz : t*h≠k*n := fun h' => hd ⟨k,h'.trans (mul_comm k n)⟩
  unfold CercaMultiplo at ha
  rcases lt_or_gt_of_ne hz with hl|hl
  · let d := k*n-t*h
    have hh : iterar d (iterar (t*h) x)=x := by rw [←sumar,Nat.add_sub_of_le hl.le,hm]
    have hm' : x≠iterar (t*h) x := by
      intro he
      have hm' := (Nat.mod_lt (t*h) hr.longitud)
      have hi : 0<t*h%n := Nat.pos_of_ne_zero (fun hz => hd (Nat.dvd_of_mod_eq_zero hz))
      exact absurd ((fase_modulo hr.vuelta (t*h)).trans he.symm) (hc.minimo _ hi hm')
    have hf : Rotacion n x (iterar (t*h) x) := ⟨hr.longitud,hr.vuelta,⟨_,rfl⟩,hm'⟩
    have hu := (girar_sin_tope hf d).2
    rw [hh,desacuerdos_sim] at hu
    refine ⟨d,by unfold d; omega,by unfold d; omega,?_⟩
    unfold distancia
    rw [hu]
    exact hv
  · refine ⟨t*h-k*n,by omega,by omega,?_⟩
    have hh : iterar (t*h) x=iterar (t*h-k*n) x := by
      conv => lhs; arg 1; rw [←Nat.add_sub_of_le hl.le]
      rw [sumar,hm]
    unfold distancia at *
    rwa [hh] at hv

#print axioms multiple
#print axioms acortar
end Camaleonas.Movil
