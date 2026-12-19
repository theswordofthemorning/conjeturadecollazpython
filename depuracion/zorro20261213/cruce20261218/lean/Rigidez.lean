import Reserva

/-!
  Las citas que se adelantan al reloj crítico por 50 veces el margen
  sólo pueden realizarse a coeficientes iguales. Con pendientes que son
  potencias de 3, los dos índices de T han de coincidir.
-/
namespace RelojesLibres
open Finset CollatzLocal CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power
open scoped Classical
variable {a b c d x y u i j : ℕ} {M z P Q : ℝ}
variable {E : ℝ}

theorem retraso (h : Reserva E a b u x) (g : Reserva E c d u y)
    (hi : Temprano E u i) (hj : Temprano E u j) (he : advance x i=advance y j) :
    (a:ℝ)*2^(j-i) ≤ Real.exp (25*E) := by
  have hx := abs_le.mp (h.camino hi i le_rfl).1
  have hy := abs_le.mp (g.camino hj j le_rfl).1
  rw [he] at hx
  have h1 : drop*j ≤ drop*i+3*E := by
    linarith only [hx,hy,h.compara.1,g.compara.2]
  have h2 : ((j-i:ℕ):ℝ) ≤ 24*E := by
    rcases le_total i j with h'|h'
    · have h3 := mul_le_mul_of_nonneg_right drop_range.1
        (sub_nonneg.mpr (Nat.cast_le.mpr h' : (i:ℝ) ≤ j))
      rw [Nat.cast_sub h']
      linarith only [h1,h3,h.amplitud]
    rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero]
    linarith only [h.amplitud]
  have h3 : (2:ℝ)^(j-i) ≤ Real.exp (24*E) := by
    rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_exp]
    refine le_trans ?_ h2
    exact mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9])
  rw [show 25*E=E+24*E by ring,Real.exp_add]
  exact mul_le_mul (by linarith only [h.anchos.2.1,Nat.cast_nonneg (α:=ℝ) b]) h3
    (by positivity) (Real.exp_pos _).le

theorem rigidez (h : Reserva E a b u x) (g : Reserva E c d u y)
    (hi : Temprano E u i) (hj : Temprano E u j) (he : advance x i=advance y j) :
    Iguales a x i c y j :=
  iguales h.origen g.origen h.perfil.1 g.perfil.1
    (Real.one_le_exp_iff.mpr (by linarith only [h.amplitud] : 0≤25*E))
    (retraso h g hi hj he) (retraso g h hj hi he.symm) (h.alto hi) (g.alto hj) he

theorem juntos (h : Reserva E (3^a) b u x) (g : Reserva E (3^c) d u y)
    (hi : Temprano E u i) (hj : Temprano E u j) (he : advance x i=advance y j) :
    i=j ∧ a+oddCount x i=c+oddCount y j :=
  sincronas (rigidez h g hi hj he)

theorem primo {p : ℕ} (h : Reserva E a b u x) (g : Reserva E c d u y)
    (hp : Nat.Prime p) (hp' : 3<p) (h1 : p ∣ a) (h2 : ¬ p ∣ c)
    (hi : Temprano E u i) (hj : Temprano E u j) :
    advance x i ≠ advance y j := by
  intro e
  have he := rigidez h g hi hj e
  unfold Iguales at he
  have hn (m : ℕ) (hm : 0<m) (he : m≤3) : ¬ p ∣ m := by
    intro hd
    have := Nat.le_of_dvd hm hd
    omega
  have hv : p ∣ c*3^oddCount y j*2^i := by
    rw [←he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
  have hf := (hp.dvd_mul.mp hv).resolve_right (fun h => hn 2 (by decide) (by decide)
    (hp.dvd_of_dvd_pow h))
  exact h2 ((hp.dvd_mul.mp hf).resolve_right (fun h => hn 3 (by decide) (by decide)
    (hp.dvd_of_dvd_pow h)))

#print axioms retraso
#print axioms rigidez
#print axioms juntos
#print axioms primo
end RelojesLibres
