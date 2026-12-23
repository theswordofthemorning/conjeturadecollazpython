import CodexBPerdidas

/- Codex B · Restricción ternaria de los testigos en el extremo izquierdo
   de cada intervalo de precisiones. No exige que el testigo maximice. -/
namespace CodexBTrito
open Salidas Reinicios Cota PrecioCamino PrecioInverso CodexBFijo CodexBRelevo
open CodexBTransporteInverso CodexBMaximo CodexBCruce CodexBPerdidas
variable {x y z d q u : ℕ} {w : ℚ}

theorem impar_anterior (e : x%3=2) :
    ∃ z, z%2=1 ∧ T z=x ∧ 3*z+1=2*x := by
  refine ⟨(2*x-1)/3,by omega,?_,by omega⟩
  rw [T,ite_eq_right (by omega)]
  omega

theorem extiende (p : T z=x) (o : z%2=1) (d : ℕ) :
    minimo (d+2) (Dest d x) ≤ 3^peso (d+1) x*(3*z) := by
  have a := menor (d+2) z
  rw [iterar,p,bruto,peso,o,p,pow_add,pow_one] at a
  unfold Dest
  exact a.trans (le_of_eq (by ring))

theorem controla (o : x%2=1) (d : ℕ) :
    2*minimo d (Dest d x) ≤ 3^peso d (T x)*(3*x+1) := by
  have a := Nat.mul_le_mul_left 2 (primera d x)
  have b := separa d x
  rw [o,mul_one,bruto,peso,o,pow_add,pow_one] at b
  unfold Dest
  linarith only [a,b]

theorem origen (h : Pendiente (q+1) d x) (o : x%2=1) :
    (q+2)*bruto (d+1) x<2*(q+1)*minimo d (Dest d x) ∧ 3*x<q+1 := by
  have hx : 0<x := by omega
  have u : 0<bruto (d+1) x := by unfold bruto;positivity
  have f := h.2
  unfold Cuenta Umbral at f
  rw [div_lt_div_iff₀ (by positivity) (by positivity),mul_right_comm (2:ℚ)] at f
  have t : (q+2)*bruto (d+1) x < 2*(q+1)*minimo d (Dest d x) := by
    rw [show q+2=q+1+1 by omega]
    exact_mod_cast f
  refine ⟨t,?_⟩
  rw [bruto,peso,o,pow_add,pow_one] at t
  apply Nat.lt_of_mul_lt_mul_left (a:=3^peso d (T x))
  linarith only [t,Nat.mul_le_mul_left (q+1) (controla o d)]

/-- Se cruza por primera vez el umbral q+1. El umbral q ya se cumplía.
    Nadie que lo impidiera justo antes admite una entrada impar directa. -/
theorem umbral_izquierdo (g : Bueno d q) (t : Bueno (d+1) (q+1))
    (h : Pendiente (q+1) d x) (o : x%2=1) : x%3≠2 := by
  intro e
  obtain ⟨z,i,p,b⟩ := impar_anterior e
  obtain ⟨a,u⟩ := origen h o
  have k := extiende p i d
  have A := g _ h.1
  have B := t _ h.1
  have L : 2*q*bruto (d+1) x < (q+1)* (3^peso (d+1) x*(3*z)) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q+2)
    have qpos : 0<q := by omega
    linarith only [Nat.mul_lt_mul_of_pos_left a (show 0<2*q by omega),
      Nat.mul_le_mul_left (2*(q+1)) A, Nat.mul_le_mul_left (q+1) B,
      Nat.mul_le_mul_left ((q+2)*(q+1)) k]
  rw [bruto] at L
  have r : 2*q*x < (q+1)*(3*z) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^peso (d+1) x)
    linarith only [L]
  linarith only [u,r,b,congrArg (fun n => q*n) b,Nat.zero_le x]

/-- Versión en el máximo real, sin redondear a 1/q. -/
theorem cima (g : Cima d w) (e : Factor d (Dest d x)=w)
    (p : 3≤Dest d x) (f : CodexBFijo.Gana x (d+1) x) : x%3≠2 := by
  intro h
  obtain ⟨z,i,t,b⟩ := impar_anterior h
  have u := extiende t i d
  have X := positivo (d+1) (show 0<Dest d x by omega)
  have Y := positivo (d+2) (show 0<Dest d x by omega)
  have k : minimo (d+1) (Dest d x)=bruto (d+1) x := f.2.symm
  have o : x%2=1 := by
    have l := sobre_cota g
    rw [←e,Factor,lt_div_iff₀ (by positivity),one_mul] at l
    apply (CodexBCapas.salto f).mp
    unfold CodexBCapas.Salto
    unfold Dest at l
    exact_mod_cast l
  obtain ⟨r,g'⟩ := CodexBMaximo.existe (d+1)
  have v := ((g'.2 _ p).trans (CodexBMaximo.baja g g')).trans e.ge
  unfold Factor at v
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at v
  have a : 2*minimo (d+1) (Dest d x)*minimo (d+1) (Dest d x) ≤
      2*minimo d (Dest d x)*minimo (d+2) (Dest d x) := by exact_mod_cast v
  have c := Nat.mul_le_mul (controla o d) u
  rw [k,bruto,peso,o,pow_add,pow_one] at a
  have du := a.trans c
  rw [peso,o,pow_add,pow_one] at du
  have v1 : 2*(3*x)*(3*x) ≤ (3*x+1)*(3*(3*z)) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^peso d (T x)*3^peso d (T x) by positivity)
    linarith only [du]
  linarith only [v1,b,congrArg (fun n => x*n) b,Nat.zero_le x]

end CodexBTrito
#print axioms CodexBTrito.origen
#print axioms CodexBTrito.umbral_izquierdo
#print axioms CodexBTrito.cima
