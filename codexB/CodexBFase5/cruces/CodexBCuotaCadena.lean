import CodexBAlzaCadena
import CodexBCadenaAguda

/- Codex B · Los cuatro umbrales para que una inversa impar
   consecutiva sea ya menor que el viajero de la fila. -/
namespace CodexBCuotaCadena
open Salidas Reinicios CodexBCadenaAguda CodexBDatosCadena CodexBAlzaCadena
variable {x y z u v q i j c : ℕ}

def cuota (c : ℕ) : ℕ := if c=2 then 2 else if c=3 then 4 else if c=4 then 5 else 7

theorem dos (c : ℕ) : 2≤cuota c := by unfold cuota;split_ifs <;> decide

theorem divide (h : Rama u y (i+j)) : ∃ z, Rama u z i ∧ Rama z y j := by
  obtain ⟨v,s,t⟩ := h
  have p : 0<v := by
    by_contra! p
    rw [Nat.eq_zero_of_le_zero p,mul_zero] at t
    omega
  let w := 2^i*(3^j*v)
  have a : w-1+1=w := Nat.sub_add_cancel (by unfold w;exact (by positivity : 0<2^i*(3^j*v)))
  refine ⟨w-1,⟨3^j*v,by rw [s,pow_add,mul_assoc],a⟩,2^i*v,?_,?_⟩
  · rw [a]
    exact mul_left_comm _ _ _
  rw [t,pow_add,mul_assoc,mul_left_comm]

theorem pega (h : Rama u z i) (t : Rama z y j) : Rama u y (i+j) := by
  obtain ⟨a,s,v⟩ := h
  obtain ⟨b,k,w⟩ := t
  have g : 3^j∣a :=
    ((show Odd (3^j:ℕ) from (by decide : Odd (3:ℕ)).pow).coprime_two_left.symm.pow_right i).dvd_of_dvd_mul_left
      ⟨b,v.symm.trans k⟩
  obtain ⟨n,rfl⟩ := g
  rw [mul_left_comm] at v
  have e : b=2^i*n := Nat.mul_left_cancel (by positivity : 0<3^j) (k.symm.trans v)
  exact ⟨n,by rw [s,pow_add,mul_assoc],by rw [w,e,pow_add,mul_assoc,mul_left_comm]⟩

theorem igual (h : Rama u y q) (t : Rama u z q) : y=z := by
  obtain ⟨a,f,g⟩ := h
  obtain ⟨b,l,k⟩ := t
  have e : a=b := Nat.mul_left_cancel (by positivity : 0<3^q) (f.symm.trans l)
  rw [e] at g
  omega

theorem primera (p : 27≤x) (l : 2≤c ∧ c≤5) (a : Ajuste x c u)
    (v : Rama u y (cuota c)) : y<x := by
  obtain ⟨_,s,t⟩ := datos a
  obtain ⟨b,e,f⟩ := v
  obtain ⟨h,g⟩ := l
  interval_cases c <;> norm_num [cuota] at s t e f <;> omega

set_option maxHeartbeats 1200000 in
theorem anterior (l : 2≤c ∧ c≤5) (a : Ajuste x c u)
    (v : Rama u y q) (j : q<cuota c) : x≤y := by
  obtain ⟨_,s,t⟩ := datos a
  obtain ⟨b,e,f⟩ := v
  obtain ⟨h,g⟩ := l
  interval_cases c <;> norm_num [cuota] at s t j <;> interval_cases q <;>
    norm_num at e f <;> omega

theorem umbral (p : 27≤x) (l : 2≤c ∧ c≤5) (a : Ajuste x c u)
    (v : Rama u y q) : y<x ↔ cuota c≤q := by
  refine ⟨fun h=>le_of_not_gt fun j=>h.not_ge (anterior l a v j),?_⟩
  intro g
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le g
  obtain ⟨z,s,t⟩ := divide v
  exact (CodexBCadenaAguda.datos t).2.2.trans_lt (primera p l a s)

end CodexBCuotaCadena
#print axioms CodexBCuotaCadena.dos
#print axioms CodexBCuotaCadena.divide
#print axioms CodexBCuotaCadena.pega
#print axioms CodexBCuotaCadena.igual
#print axioms CodexBCuotaCadena.umbral
