/- La suma de las alturas se acota desde el último valor. El impar
   en el índice t encarece los t+1 prefijos que llegan hasta él. -/
import FronterasEntrada
namespace Camaleonas.Entradas
open Salidas Huecos Repeticiones Finset Real
variable {x n : ℕ} {S : Finset Parte}

noncomputable def reloj (x n : ℕ) : ℝ :=
  ∑ t ∈ range n, ((t:ℝ)+1)*↑(iterar t x%2:ℕ)

theorem hora (x t : ℕ) :
    (1+beta)*↑(iterar t x%2:ℕ) ≤ z x (t+1)-z x t+1 := by
  by_cases hp : iterar t x%2=0
  · rw [hp,Nat.cast_zero,mul_zero]
    linarith [(z_paso x t).1]
  have ho : iterar t x%2=1 := by omega
  let u := iterar t x
  have hi : 2*((T u:ℝ)+1)=3*((u:ℝ)+1) := by
    exact_mod_cast (show 2*(T u+1)=3*(u+1) by unfold T u; split <;> omega)
  have he := congrArg Real.log hi
  rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by positivity)] at he
  rw [ho,Nat.cast_one,mul_one]
  unfold z beta
  rw [sumar]
  change 1+(log 3/log 2-1)≤log ((T u:ℝ)+1)/log 2-log ((u:ℝ)+1)/log 2+1
  have hd : 0<log 2 := log_pos (by norm_num)
  field_simp
  linarith

theorem desde_final (x n : ℕ) :
    2*(∑ t ∈ range n, z x t)+2*(1+beta)*reloj x n ≤
      (n:ℝ)*(2*z x n+n+1) := by
  induction n with
  | zero => simp [reloj]
  | succ n ih =>
    have hh := mul_le_mul_of_nonneg_left (hora x n) (show 0≤(n:ℝ)+1 by positivity)
    have hr : reloj x (n+1)=reloj x n+((n:ℝ)+1)*↑(iterar n x%2:ℕ) := by
      unfold reloj; rw [sum_range_succ]
    rw [sum_range_succ,hr,Nat.cast_succ]
    linarith only [ih,hh]

noncomputable def cuadrados (S : Finset Parte) :=
  ∑ p ∈ S, (↑(p.l-p.h:ℕ):ℝ)^2

theorem coste_final (hl : Lectura x n S) (hc : Abierta x S) :
    (2+beta)*cuadrados S + 2*(1+beta)^2*reloj x n+(z x n)^2 ≤
      (1+beta)*n*(2*z x n+n+(1+beta))+(z x 0)^2 := by
  have hv : (2+beta)*cuadrados S+(z x n)^2 ≤
      (1+beta)*(2*(∑ t ∈ range n, z x t)+beta*n)+(z x 0)^2 := by
    simpa [area,extremo,caida,usado,cuadrados,mul_comm beta] using
      partida (w:=fun _ => 1) (fun _ _ _ => le_rfl) (by intros; norm_num) hl hc
  have hw := mul_le_mul_of_nonneg_left (desde_final x n)
    (show 0≤1+beta by linarith [beta_pos])
  linarith only [hv,hw]

theorem vuelta (h : iterar n x=x) (hl : Lectura x n S) (hc : Abierta x S) :
    (2+beta)*cuadrados S + 2*(1+beta)^2*reloj x n ≤
      (1+beta)*n*(2*z x 0+n+(1+beta)) := by
  have hh : z x n=z x 0 := by simp [z,h,iterar]
  have hv := coste_final hl hc
  rw [hh] at hv
  linarith

#check coste_final
#print axioms hora
#print axioms desde_final
#print axioms coste_final
#print axioms vuelta
end Camaleonas.Entradas
