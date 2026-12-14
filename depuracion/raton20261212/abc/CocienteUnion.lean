/- Una pieza de longitud h+r tiene h entradas de período y r
   comparaciones. Se permite cortar la última repetición. -/
import AfinUnion
namespace Camaleonas.Uniones
open Salidas TresUnos PasoGiro
variable {h x y r : ℕ}

def Mismas (r x y : ℕ) := ∀ t<r, iterar t x%2=iterar t y%2

structure Tramo (x h r : ℕ) : Prop where
  positivo : 0<h
  periodo : Mismas r x (iterar h x)
  distintas : iterar h x≠x

theorem restar (hp : Mismas r x y) :
    peso r x=peso r y ∧
    (2:ℤ)^r*((iterar r y:ℤ)-iterar r x)=3^peso r x*((y:ℤ)-x) := by
  induction r generalizing x y with
  | zero => simp [iterar,peso]
  | succ r ih =>
    have ht : x%2=y%2 := hp 0 (by omega)
    obtain ⟨hw,hd⟩ := ih (x:=T x) (y:=T y) (fun t h => hp (t+1) (by omega))
    have hu : 2*((T y:ℤ)-T x)=3^(x%2)*((y:ℤ)-x) := by
      rcases (show x%2=0 ∨ x%2=1 by omega) with he|he
      · rw [he,pow_zero]; simp [T,←ht,he]; omega
      · rw [he,pow_one]; simp [T,←ht,he]; omega
    rw [peso,peso,iterar,iterar,pow_succ',pow_add,mul_assoc,hd,mul_left_comm,hu,←mul_assoc]
    exact ⟨by omega,rfl⟩

theorem cociente (hp : Mismas r x y) :
    ∃ k : ℤ, (y:ℤ)-x=2^r*k ∧ (iterar r y:ℤ)-iterar r x=3^peso r x*k := by
  have ht := (restar hp).2
  have hu := dvd_mul_right ((2:ℤ)^r) ((iterar r y:ℤ)-iterar r x)
  rw [ht,←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at hu
  have hd : (2:ℤ)^r ∣ (y:ℤ)-x := by
    rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow]
    exact ((show Nat.Coprime 2 3 by decide).pow r (peso r x)).dvd_of_dvd_mul_left hu
  obtain ⟨k,hk⟩ := hd
  rw [hk,mul_left_comm ((3:ℤ)^_)] at ht
  exact ⟨k,hk,mul_left_cancel₀ (by positivity) ht⟩

structure Extremos (x h r : ℕ) (k : ℤ) : Prop where
  no_nulo : k≠0
  valor : (iterar h x:ℤ)-x=2^r*k
  entrada : pendiente h x*x+aditivo h x=2^(h+r)*k
  salida : pendiente h x*iterar (h+r) x+aditivo h (iterar r x)=3^peso (h+r) x*k

theorem extremos (hp : Tramo x h r) : ∃ k, Extremos x h r k := by
  obtain ⟨k,hk,ht⟩ := cociente hp.periodo
  have hh := (restar hp.periodo).1
  have hw := producto_pesos h r x
  have ha := producto_pesos r h x
  rw [add_comm r h] at ha
  have he : peso h (iterar r x)=peso h x := by omega
  rw [←sumar] at ht
  refine ⟨k,?_,hk,?_,?_⟩
  · intro hz; rw [hz,mul_zero] at hk
    have := hp.distintas; omega
  · unfold pendiente aditivo
    rw [pow_add, mul_assoc,←hk]
    ring
  · unfold pendiente aditivo
    rw [←sumar,add_comm r h,he,hw,←hh,pow_add,mul_assoc,←ht]
    ring

theorem tamano {k : ℤ} (hk : Extremos x h r k) :
    2^(h+r)*k.natAbs≤3^h*(x+1) := by
  have hh := Int.natAbs_add_le (pendiente h x*x) (aditivo h x)
  rw [hk.entrada,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow] at hh
  rw [mul_add,mul_one]
  exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (pendiente_corta h x))
    (error_corto h x))

#print axioms restar
#print axioms cociente
#print axioms extremos
#print axioms tamano
end Camaleonas.Uniones
