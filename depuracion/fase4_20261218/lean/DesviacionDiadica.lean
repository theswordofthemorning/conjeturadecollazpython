import CuentaPar

/- Si A recorre residuos distintos y z los multiplicadores, pocos z
   dejan vacía una ventana prefijada. Cota entera sin independencia
   de los eventos para elementos distintos de A. -/
namespace DesviacionDiadica
open Finset CancelacionPar CuentaPar

def desvio (A : Finset ℕ) (g d z c : ℕ) : ℤ :=
  g*(∑ a ∈ A, marca g d (c+a*z))-(d:ℤ)*A.card

def cuadrado (A : Finset ℕ) (M g d t : ℕ) : ℤ :=
  ∑ z ∈ range M, ∑ c ∈ range d, (desvio A g d z (c+t))^2

theorem doble (A : Finset ℕ) (g d z c : ℕ) :
    desvio A (g*2) d z c = desvio A g d z c + g*total A g d z c := by
  unfold desvio total pulso
  rw [sum_sub_distrib,←mul_sum,Nat.cast_mul]
  push_cast
  ring

theorem uno (A : Finset ℕ) (g d z c : ℕ) :
    2*(desvio A (g*2) d z c)^2 ≤
      3*(desvio A g d z c)^2 + 6*(g:ℤ)^2*(total A g d z c)^2 := by
  rw [doble]
  linarith only [sq_nonneg (desvio A g d z c - 2*g*total A g d z c)]

theorem estimacion (A : Finset ℕ) (M g d t : ℕ) :
    2*cuadrado A M (g*2) d t ≤ 3*cuadrado A M g d t +
      6*(g:ℤ)^2*∑ z ∈ range M, ∑ c ∈ range d, (total A g d z (c+t))^2 := by
  unfold cuadrado
  simp only [mul_sum,←sum_add_distrib]
  exact sum_le_sum fun z _ => sum_le_sum fun c _ => uno A g d z (c+t)

theorem escala (A : Finset ℕ) (M d t : ℕ) (p : 0<d)
    (pot : ∃ n, d=2^n) (altura : ∀ b ∈ A,b<M)
    (s : ℕ) (div : d*2^s ∣ M) :
    cuadrado A M (d*2^s) d t ≤ 3*(A.card:ℤ)*d*M^2*(d*2^s:ℕ) := by
  induction s with
  | zero =>
    have f : ∀ z c, desvio A d d z c=0 := by
      intro z c
      have h : ∀ x, marca d d x=1 := fun x => if_pos (Nat.mod_lt x p)
      simp [desvio,h]
    simp only [pow_zero,mul_one,cuadrado,f]
    simp
    positivity
  | succ s ih =>
    let g:=d*2^s
    have r : d*2^(s+1)=g*2 := by unfold g; ring
    have b : d≤g := Nat.le_mul_of_pos_right _ (by positivity)
    have y : ∃ n,g=2^n := by
      obtain ⟨n,f⟩:=pot
      exact ⟨n+s,by unfold g; rw [f,pow_add]⟩
    rw [r] at div ⊢
    obtain ⟨e,f⟩:=div
    have hi : cuadrado A M g d t ≤ 3*(A.card:ℤ)*d*M^2*g :=
      ih ⟨2*e,by rw [f,Nat.mul_assoc]⟩
    have he:=energia A t (by omega : 0<g) b f.symm y altura
    have z : (g:ℤ)*2*e=M := by exact_mod_cast f.symm
    have y1:=mul_le_mul_of_nonneg_left he (show 0≤6*(g:ℤ)^2 by positivity)
    have y2 : 6*(g:ℤ)^2*((A.card:ℤ)*e*M*d)=3*(A.card:ℤ)*d*M^2*g := by
      calc
        _ = 3*(A.card:ℤ)*d*M*g*(g*2*e) := by ring
        _ = _ := by rw [z]; ring
    rw [y2] at y1
    have i:=estimacion A M g d t
    push_cast
    linarith only [i,y1,hi]

def malas (A : Finset ℕ) (M d b : ℕ) : Finset ℕ :=
  (range M).filter (fun z => ∀ a ∈ A, 2*d≤(a*z+b)%M)

theorem vacia {A : Finset ℕ} {M d b z : ℕ} (m : z ∈ malas A M d b) (c : ℕ)
    (h : c<d) : desvio A M d z (c+(b+M-d)) = -(d:ℤ)*A.card := by
  by_cases a0 : A=∅
  · simp [desvio,a0]
  have f:= (mem_filter.mp m).2
  have t : ∀ a ∈ A, marca M d (c+(b+M-d)+a*z)=0 := by
    intro a r
    have i:=f a r
    have m0 : 0<M:=by have := mem_range.mp (mem_filter.mp m).1; omega
    have l:=Nat.mod_lt (a*z+b) m0
    have v : (c+(b+M-d)+a*z)%M = (a*z+b)%M-d+c := by
      have e : c+(b+M-d)+a*z = (a*z+b)%M-d+c + M*((a*z+b)/M+1) := by
        rw [Nat.mul_add,Nat.mul_one]
        have := Nat.mod_add_div (a*z+b) M
        omega
      rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    unfold marca
    rw [v,if_neg (by omega)]
  unfold desvio
  rw [sum_eq_zero t,mul_zero,zero_sub,neg_mul]

theorem dispersion (A : Finset ℕ) (d M s b : ℕ) (p : 0<d)
    (pot : ∃ n,d=2^n) (e : M=d*2^s) (altura : ∀ a ∈ A,a<M) :
    (↑(malas A M d b).card:ℤ)*A.card ≤ 3*(M:ℤ)*2^(2*s) := by
  by_cases a0 : A=∅
  · simp [a0]
  let B:=malas A M d b
  have t := escala A M d (b+M-d) p pot altura s (dvd_of_eq e.symm)
  rw [←e] at t
  have lo : (B.card:ℤ)*d*((d:ℤ)*A.card)^2 ≤ cuadrado A M M d (b+M-d) := by
    apply le_trans (b:=∑ z ∈ B, ∑ c ∈ range d, (desvio A M d z (c+(b+M-d)))^2)
    · have f : ∀ z ∈ B, ∑ c ∈ range d, (desvio A M d z (c+(b+M-d)))^2 =
          (d:ℤ)*(d*A.card)^2 := by
        intro z hz
        calc
          _ = ∑ _c ∈ range d, ((d:ℤ)*A.card)^2 := sum_congr rfl fun c hc => by
            rw [vacia hz c (mem_range.mp hc),neg_mul,neg_sq]
          _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
      rw [mul_assoc,←nsmul_eq_mul,←sum_const]
      exact le_of_eq (sum_congr rfl fun z hz => (f z hz).symm)
    unfold cuadrado
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _
  have n : 0<A.card:=Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr a0)
  change (B.card:ℤ)*A.card ≤ _
  apply le_of_mul_le_mul_right _ (show (0:ℤ)<d^3*(A.card:ℤ) by positivity)
  calc
    _ = (B.card:ℤ)*d*((d:ℤ)*A.card)^2 := by ring
    _ ≤ _ := le_trans lo t
    _ = _ := by rw [e,pow_mul']; push_cast; ring

#print axioms estimacion
#print axioms escala
#print axioms vacia
#print axioms dispersion
end DesviacionDiadica
