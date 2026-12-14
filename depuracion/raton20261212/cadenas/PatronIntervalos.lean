/- La excepción de cola periódica desaparece si el patrón tiene
   multiplicador al menos uno. Se coteja para cada fase del patrón. -/
import PeriodosIntervalos
namespace Camaleonas.Intervalos
open Salidas Subespacios Finset PasoGiro TresUnos
variable {k h n x : ℕ} {w : ℕ → ℕ}

theorem plantillas (hs : Concentracion) (a : ℕ) (ha : 0<a) :
    ∃ E : ℕ, ∀ {n k h b x L : ℕ} {w : ℕ → ℕ} {I : Finset ℕ},
      0<x → x<2^b → 0<h → (∀ t, w (t+h)=w t) → 2*k≤n →
      0<L → Cubre (Error x w) n L I →
      (iterar h (iterar k x)=iterar k x ∧ ∀ i, iterar (k+i) x%2=w (k+i)) ∨
      a*(k/(b+h+L)).log2 ≤ I.card+E := by
  obtain ⟨E,hE⟩ := escalas hs (2*a) (by omega)
  refine ⟨E+a*a,?_⟩
  intro n k h b x L w I hx hb hh hw hn hL hc
  by_cases hl : k<b+h
  · right
    simp [Nat.div_eq_of_lt (show k<b+h+L by omega),Nat.log2]
  by_cases he : iterar k x=iterar k (iterar h x)
  · by_cases hf : ∀ i<h, iterar (k+i) x%2=w (k+i)
    · left
      refine ⟨?_,cola_exacta hw hh he hf⟩
      rw [←sumar,add_comm,sumar]; exact he.symm
    right
    push Not at hf
    have hi := vueltas_con_error hw hh hL hn hc he hf
    have ht : k/(b+h+L)≤k/(h+L) := Nat.div_le_div_left (by omega) (by omega)
    have hj := log_entero a (k/(b+h+L))
    omega
  right
  have hz := hb.trans_le (Nat.pow_le_pow_right (by decide) (show b≤b+h by omega))
  obtain ⟨J,hJ,hd⟩ := trasladar hw (show h+k≤n by omega) hc
  have hu := hE hx (iterado_positivo hx h) hz (salida_bits hb h) he hL hd
  rw [mul_assoc] at hu
  omega

theorem precio (t x : ℕ) : 3^peso t x*x≤2^t*iterar t x := by
  induction t generalizing x with
  | zero => simp [peso,iterar]
  | succ t ih =>
    have he : 3^(x%2)*x≤2*T x := by
      rcases (show x%2=0 ∨ x%2=1 by omega) with h|h
      · rw [h,pow_zero]; unfold T; split <;> omega
      · rw [h,pow_one]; unfold T; split <;> omega
    rw [peso,iterar,pow_add,mul_assoc,pow_succ,mul_comm _ 2,mul_assoc]
    apply (Nat.mul_le_mul_left _ he).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (ih (T x))

theorem suma_peso (t x : ℕ) : peso t x=∑ i ∈ range t, iterar i x%2 := by
  induction t generalizing x with
  | zero => simp [peso]
  | succ t ih =>
    rw [peso,sum_range_succ',ih]
    simp [iterar]

theorem sin_cola (hx : 0<x) (hh : 0<h) (hw : ∀ t, w (t+h)=w t)
    (hp : 2^h≤3^(∑ i ∈ range h, w i))
    (he : iterar h (iterar k x)=iterar k x) (hf : ∀ i, iterar (k+i) x%2=w (k+i)) :
    False := by
  have hq : peso h (iterar k x)=∑ i ∈ range h, w i := by
    have hu := sum_range_add w k h
    have hv := sum_range_add w h k
    rw [add_comm h] at hv
    have hd : ∑ i ∈ range k, w (h+i) = ∑ i ∈ range k, w i :=
      sum_congr rfl (fun i _ => by rw [add_comm,hw])
    rw [hd] at hv
    rw [suma_peso]
    have ht : ∑ i ∈ range h, iterar i (iterar k x)%2 = ∑ i ∈ range h, w (k+i) :=
      sum_congr rfl (fun i _ => by rw [←sumar,hf])
    omega
  have ha := precio h (iterar k x)
  rw [he,hq] at ha
  have hb := Nat.le_of_mul_le_mul_right ha (iterado_positivo hx k)
  have hc := le_antisymm hp hb
  have ho : Odd (2^h : ℕ) := by rw [hc]; exact (show Odd (3:ℕ) by decide).pow
  have ht : (2:ℕ) ∣ 2^h := dvd_pow_self _ (by omega)
  rw [Nat.odd_iff] at ho
  omega

#check plantillas
#print axioms plantillas
#print axioms sin_cola
end Camaleonas.Intervalos
