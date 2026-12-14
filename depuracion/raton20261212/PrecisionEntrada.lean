/- Precisión relativa antes de una primera entrada, uniforme al alejarse del final. -/
import ClasesFinitas
import ParesMarcas

namespace Extensiones
open Salidas TresUnos

def Visita (y b t : ℕ) := iterar t (U b)=y ∧ ∀ j, j<t → iterar j (U b)≠y

theorem simple_visita {y b t : ℕ} (hv : Visita y b t) : Simple (U b) t := by
  have hn (i j : ℕ) (hl : i<j) (hj : j<t) (he : iterar i (U b)=iterar j (U b)) : False := by
    have hh := desplazar he (t-j)
    rw [show j+(t-j)=t by omega,hv.1] at hh
    exact hv.2 _ (by omega) hh
  intro i j hi hj he
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (hn i j h hj he)
  · exact h
  exact False.elim (hn j i h hi he.symm)

theorem apartar_uno (y z : ℕ) :
    ∃ L, ∀ b t j, Visita y b t → j+L<t → iterar j (U b)≠z := by
  by_cases h : ∃ r, iterar r z=y
  · obtain ⟨r,hr⟩ := h
    refine ⟨r,?_⟩
    intro b t j hv hj he
    exact hv.2 _ hj (by rw [sumar,he,hr])
  refine ⟨0,?_⟩
  intro b t j hv hj he
  exact h ⟨t-j,by rw [←he,←sumar,show j+(t-j)=t by omega,hv.1]⟩

theorem apartar_inicios (y A : ℕ) :
    ∃ L, ∀ b t j, Visita y b t → j+L<t → A ≤ iterar j (U b) := by
  induction A with
  | zero => exact ⟨0,fun _ _ _ _ _ => Nat.zero_le _⟩
  | succ A ih =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨N,hN⟩ := apartar_uno y A
    refine ⟨L+N,?_⟩
    intro b t j hv hj
    have := hL b t j hv (by omega)
    have := hN b t j hv (by omega)
    omega

def escala_real (b t : ℕ) := 8*2^t*iterar t (U b)
def potencia_marca (b t : ℕ) := 3^(2*b+peso t (U b))
def Precisa (b t M : ℕ) :=
  M*escala_real b t ≤ (M+1)*potencia_marca b t ∧
  M*potencia_marca b t ≤ (M+1)*escala_real b t

theorem inferior_entrada {b M : ℕ} (hu : M≤U b) (t : ℕ) :
    M*potencia_marca b t≤(M+1)*escala_real b t := by
  unfold potencia_marca escala_real
  rw [Nat.pow_add,Nat.pow_mul,show 3^2=9 by decide,←nueve,
      Nat.mul_comm (8*U b+1)]
  have hh := (PodaM.intervalo t (U b)).1
  calc
    _ = 3^peso t (U b)*(M*(8*U b+1)) := by ac_rfl
    _ ≤ 3^peso t (U b)*((M+1)*(8*U b)) := by
      apply Nat.mul_le_mul_left
      rw [Nat.mul_add,Nat.add_mul]
      omega
    _ = (M+1)*8*(3^peso t (U b)*U b) := by ac_rfl
    _ ≤ (M+1)*8*(2^t*iterar t (U b)) := Nat.mul_le_mul_left _ hh
    _ = _ := by ac_rfl

theorem superior_entrada {b t M : ℕ} (hp : 0<M)
    (hh : logMarca b t ≤ Real.log (((M:ℝ)+1)/M)) :
    M*escala_real b t ≤ (M+1)*potencia_marca b t := by
  have hpos : 0<(M:ℝ) := by exact_mod_cast hp
  unfold logMarca at hh
  have hl := (Real.log_le_log_iff (by positivity) (by positivity)).mp hh
  have hv := (div_le_div_iff₀ (by positivity) hpos).mp hl
  have hn : 2^t*(8*iterar t (U b)+1)*M ≤ (M+1)*3^(2*b+peso t (U b)) := by
    exact_mod_cast hv
  unfold potencia_marca escala_real
  apply Nat.le_trans _ hn
  rw [Nat.mul_comm _ M,Nat.mul_assoc 8,Nat.mul_left_comm 8]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem precision_entrada (y M : ℕ) (hp : 0<M) :
    ∃ L, ∀ b t j, Visita y b t → j+L<t → Precisa b j M := by
  let e := Real.log (((M:ℝ)+1)/M)
  have he : 0<e := Real.log_pos ((one_lt_div (by positivity : (0:ℝ)<M)).mpr (by linarith))
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2*topeS/e) (by norm_num : (1:ℝ)<2)
  have hh : 2*topeS<e*2^m := by rw [mul_comm e]; exact (div_lt_iff₀ he).mp hm
  obtain ⟨L,hL⟩ := apartar_inicios y (M+2^(100*m))
  refine ⟨L,?_⟩
  intro b t j hv hj
  have hx : Simple (U b) j := fun a c ha hc => simple_visita hv a c (by omega) (by omega)
  have hc := acotar_ajuste (m:=m) hx (by
    intro k hk
    have := hL b t k hv (by omega)
    omega)
  have hu := hL b t 0 hv (by omega)
  rw [iterar] at hu
  refine ⟨superior_entrada hp ?_,inferior_entrada ((Nat.le_add_right M _).trans hu) _⟩
  exact le_of_lt (lt_of_mul_lt_mul_right (lt_of_le_of_lt hc hh) (by positivity))

end Extensiones

#print axioms Extensiones.simple_visita
#print axioms Extensiones.apartar_inicios
#print axioms Extensiones.precision_entrada
