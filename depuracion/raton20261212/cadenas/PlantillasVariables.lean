/- El período y la palabra pueden elegirse al final. Si el recorrido
   ya se cerró, queda o coincidencia perpetua o un error por vuelta. -/
import ErroresPeriodicos
namespace Camaleonas.Subespacios
open Salidas PasoGiro

theorem log_entero (a u : ℕ) : a*u.log2 ≤ u+a*a := by
  by_cases hu : u=0
  · simp [hu,Nat.log2]
  by_cases he : u.log2≤a
  · exact (Nat.mul_le_mul_left a he).trans (Nat.le_add_left _ _)
  have hv : a*(u.log2-a)≤2^a*2^(u.log2-a) :=
    Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt Nat.lt_two_pow_self)
  rw [←pow_add,Nat.add_sub_of_le (by omega : a≤u.log2)] at hv
  have hi := hv.trans (Nat.log2_self_le hu)
  have hh := Nat.add_le_add_right hi (a*a)
  rwa [←mul_add,Nat.sub_add_cancel (by omega : a≤u.log2)] at hh

theorem plantillas (hS : SubespaciosFijos) (a : ℕ) (ha : 0<a) :
    ∃ E : ℕ, ∀ {n k h b x : ℕ} {w : ℕ → ℕ},
      0<x → x<2^b → 0<h → (∀ t, w (t+h)=w t) → 2*k≤n →
      (iterar h (iterar k x)=iterar k x ∧ ∀ i, iterar (k+i) x%2=w (k+i)) ∨
      a*(k/(b+h)).log2 ≤ errores n x w+E := by
  obtain ⟨E,hE⟩ := separacion_orbitas hS (2*a) (by omega)
  refine ⟨E+a*a,?_⟩
  intro n k h b x w hx hb hh hw hn
  by_cases hl : k<b+h
  · right
    simp [Nat.div_eq_of_lt hl,Nat.log2]
  by_cases he : iterar k x=iterar k (iterar h x)
  · by_cases hf : ∀ i<h, iterar (k+i) x%2=w (k+i)
    · left
      refine ⟨?_,cola_exacta hw hh he hf⟩
      rw [←sumar,add_comm,sumar]; exact he.symm
    right
    push Not at hf
    have hu : h*(k/(b+h))≤k :=
      (Nat.mul_le_mul_right _ (show h≤b+h by omega)).trans (Nat.mul_div_le _ _)
    have hi := (error_por_vuelta hw he hf (k/(b+h))).trans
      (errores_mono x w (show k+h*(k/(b+h))≤n by omega))
    have hj := log_entero a (k/(b+h))
    omega
  right
  have hz := hb.trans_le (Nat.pow_le_pow_right (by decide) (show b≤b+h by omega))
  have hu := hE hx (iterado_positivo hx h) hz (salida_bits hb h) he
  have hv := ambos_extremos (x:=x) hw (show h+k≤n by omega)
  rw [mul_assoc] at hu
  omega

#check plantillas
#print axioms log_entero
#print axioms plantillas
end Camaleonas.Subespacios
