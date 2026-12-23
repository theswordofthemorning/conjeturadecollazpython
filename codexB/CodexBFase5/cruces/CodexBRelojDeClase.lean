import CodexBSaldoAtajo
import Mathlib.Dynamics.PeriodicPts.Defs

/- Codex B · Cualquier clase positiva admite relojes compatibles
   con un número arbitrariamente grande de casillas. -/
namespace CodexBRelojDeClase
open Hienas CodexBSaldoRelativo CodexBDensidadGao Function
variable {m c k d z x : ℕ}

theorem pasado (h : Coherente (C^[k] z) c m) : Coherente z c m := by
  intro i j e
  have q : C^[i] (C^[k] z)=C^[j] (C^[k] z) := by
    rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm i,Nat.add_comm j,
      iterate_add_apply,iterate_add_apply,e]
  have v := (h i j q).add_left (saldo c k z)
  rw [←suma,←suma,Nat.add_comm k i,Nat.add_comm k j,suma,suma,e] at v
  exact Nat.ModEq.add_right_cancel' _ v

theorem repite (e : C^[d] z=z) (f : saldo c d z ≡ 0 [MOD m]) (a b : ℕ) :
    saldo c (d*a+b) z ≡ saldo c b z [MOD m] := by
  induction a with
  | zero => simp only [mul_zero,zero_add];exact Nat.ModEq.refl _
  | succ a ih =>
    rw [Nat.mul_succ,Nat.add_comm (d*a),Nat.add_assoc,suma,e]
    exact (f.add ih).trans (by rw [zero_add])

theorem periodico (p : 0<minimalPeriod C z)
    (f : saldo c (minimalPeriod C z) z ≡ 0 [MOD m]) : Coherente z c m := by
  have t (i : ℕ) :
      saldo c i z ≡ saldo c (i%minimalPeriod C z) z [MOD m] := by
    have s := repite iterate_minimalPeriod f (i/minimalPeriod C z) (i%minimalPeriod C z)
    rwa [Nat.div_add_mod] at s
  intro i j e
  have a : i%minimalPeriod C z=j%minimalPeriod C z := by
    apply iterate_injOn_Iio_minimalPeriod (f:=C) (x:=z) (Nat.mod_lt i p) (Nat.mod_lt j p)
    simp only [iterate_mod_minimalPeriod_eq,e]
  have r := t i
  rw [a] at r
  exact r.trans (t j).symm

theorem puro (e : triples d z=0) : z=2^d*C^[d] z := by
  induction d generalizing z with
  | zero => simp
  | succ d ih =>
    rw [triples] at e
    have p : z%2=0 := by split at e <;> omega
    have g : C z=2^d*C^[d] (C z) := ih (by omega)
    rw [iterate_succ_apply,pow_succ',mul_assoc,←g,C_par p]
    omega

theorem impar (v : 0<z) (p : 0<d) (e : C^[d] z=z) : 0<triples d z := by
  by_contra! a
  have t := puro (Nat.eq_zero_of_le_zero a)
  rw [e] at t
  have q := Nat.mul_le_mul_right z (Nat.le_self_pow p.ne' 2)
  omega

theorem grande (v : 0<z) (p : 0<minimalPeriod C z) (b : ℕ) :
    ∃ c m, b<m ∧ Coherente z c m := by
  let d := minimalPeriod C z
  let w := triples d z
  let h := mitades d z
  have r : 0<w := impar v p iterate_minimalPeriod
  refine ⟨h*b,1+b*w,by have := Nat.le_mul_of_pos_right b r;omega,periodico p ?_⟩
  apply Nat.modEq_zero_iff_dvd.mpr
  exact ⟨h,show h+h*b*w=(1+b*w)*h by ring⟩

theorem suficientes (v : 0<z) (b : ℕ) : ∃ c m, b<m ∧ Coherente z c m := by
  by_cases h : ∃ i j, i<j ∧ C^[i] z=C^[j] z
  · obtain ⟨i,j,p,e⟩ := h
    have g : IsPeriodicPt C (j-i) (C^[i] z) := by
      rw [IsPeriodicPt,IsFixedPt,←iterate_add_apply,Nat.sub_add_cancel p.le,e]
    have t : 0<C^[i] z := by
      by_contra! q
      have l := cota_inferior i z
      rw [Nat.eq_zero_of_le_zero q,mul_zero] at l
      omega
    obtain ⟨c,m,l,s⟩ := grande t (g.minimalPeriod_pos (by omega)) b
    exact ⟨c,m,l,pasado s⟩
  refine ⟨0,b+1,by omega,fun i j e=>?_⟩
  rcases lt_trichotomy i j with l|rfl|l
  · exact False.elim (h ⟨i,j,l,e⟩)
  · exact Nat.ModEq.refl _
  exact False.elim (h ⟨j,i,l,e.symm⟩)

end CodexBRelojDeClase
#print axioms CodexBRelojDeClase.pasado
#print axioms CodexBRelojDeClase.periodico
#print axioms CodexBRelojDeClase.grande
#print axioms CodexBRelojDeClase.suficientes
