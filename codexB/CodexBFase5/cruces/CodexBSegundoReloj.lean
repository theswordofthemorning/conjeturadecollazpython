import CodexBCotaCiclo

/- Codex B · Si las trayectorias se sincronizan en T con pesos
   distintos, un empate en un segundo reloj obliga a un ciclo
   de longitud clásica acotada en términos de esa diferencia. -/
namespace CodexBSegundoReloj
open Hienas CodexBDensidadGao CodexBSaldoRelativo CodexBEncuentroReloj
open CodexBRelojCiclico CodexBCotaCiclo Function Salidas Reinicios
variable {d z x c m s D : ℕ}

def brecha (d x z : ℕ) := Nat.dist (peso d x) (peso d z)

theorem modulo (a b c m : ℕ) :
    c*a≡c*b [MOD m] ↔ m∣c*Nat.dist a b := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.modEq_iff_dvd' (Nat.mul_le_mul_left c h),
      Nat.mul_sub_left_distrib]
  rw [show (c*a≡c*b [MOD m]) ↔ (c*b≡c*a [MOD m]) from
    ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩,Nat.dist_comm,Nat.dist_eq_sub_of_le h,
    Nat.modEq_iff_dvd' (Nat.mul_le_mul_left c h),Nat.mul_sub_left_distrib]

theorem reduce (p : Coherente z c m) (e : iterar d x=iterar d z) :
    Casilla z c m 0 0 x ↔ m∣c*brecha d x z := by
  rw [CodexBSaldoAtajo.atajo p e,zero_add,zero_add,brecha,←modulo]
  exact ⟨Nat.ModEq.add_left_cancel' d,fun h=>h.add_left d⟩

theorem criterio (p : 0<largo z s) (e : iterar d x=iterar d z) (c : ℕ) :
    Empata z c x ↔ costo z s c∣c*brecha d x z := by
  rw [CodexBRelojCiclico.criterio p,reduce (compatible p c) e]

theorem hay_ciclo (e : iterar d x=iterar d z) (r : 0<brecha d x z)
    (t : 0<c) (h : Empata z c x) : ∃ s, 0<largo z s := by
  by_contra! g
  have f : Coherente z c 0 := by
    intro i j a
    have u (i j : ℕ) (a : C^[i] z=C^[j] z) (l : i<j) : False := by
      have v : IsPeriodicPt C (j-i) (C^[i] z) := by
        rw [IsPeriodicPt,IsFixedPt,←iterate_add_apply,Nat.sub_add_cancel l.le,a]
      exact (g i).not_gt (v.minimalPeriod_pos (by omega))
    rcases lt_trichotomy i j with l|rfl|l
    · exact (u i j a l).elim
    · exact Nat.ModEq.refl _
    exact (u j i a.symm l).elim
  have l := (reduce f e).mp (cae h _)
  exact (Nat.mul_pos t r).ne' (zero_dvd_iff.mp l)

theorem dos_divisores (h : costo z s c∣c*D) : costo z s c∣H z s*D := by
  have e : costo z s c*D=H z s*D+c*D*W z s := by unfold costo;ring
  have g := Nat.dvd_sub (dvd_mul_right (costo z s c) D) (dvd_mul_of_dvd_left h (W z s))
  rwa [e,Nat.add_sub_cancel] at g

theorem limites (v : 0<z) (p : 0<largo z s) (r : 0<D)
    (t : 0<c) (h : costo z s c∣c*D) :
    largo z s≤c*D ∧ c+2≤2*D ∧ (c+2=2*D → H z s=2*W z s) := by
  have j := Nat.le_of_dvd (Nat.mul_pos t r) h
  have l := Nat.le_of_dvd (Nat.mul_pos (divisiones p) r) (dos_divisores h)
  have g : H z s+W z s=largo z s := suma_cuentas _ _
  have q := Nat.le_mul_of_pos_left (W z s) t
  have b := superior v s
  unfold costo at j l
  have k := Nat.mul_le_mul_right c b
  have u : c+2≤2*D := Nat.le_of_mul_le_mul_right (by nlinarith only [k,l]) (divisiones p)
  refine ⟨by omega,u,fun a=>?_⟩
  apply Nat.le_antisymm b
  apply Nat.le_of_mul_le_mul_right _ t
  nlinarith only [l,congrArg (fun j=>j*H z s) a]

theorem clasico (e : iterar d x=iterar d z) (r : 0<brecha d x z)
    (h : ∃ k, C^[k] x=C^[k] z) : ∃ s, 0<largo z s ∧ largo z s∣brecha d x z := by
  have f := (solo_fecha z x).mpr h
  obtain ⟨i,p⟩ := hay_ciclo e r (by decide) f
  have g := (criterio p e 1).mp f
  have y : costo z i 1=largo z i := by
    rw [costo,one_mul]
    exact suma_cuentas _ _
  rw [y,one_mul] at g
  exact ⟨i,p,g⟩

end CodexBSegundoReloj
#print axioms CodexBSegundoReloj.criterio
#print axioms CodexBSegundoReloj.hay_ciclo
#print axioms CodexBSegundoReloj.limites
#print axioms CodexBSegundoReloj.clasico
