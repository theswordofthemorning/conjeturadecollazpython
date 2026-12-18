import Std

/-! Potencial del desfase. Tras eliminar un denominador común, U=V/M,
    con M el mayor de los dos coeficientes y V=max M |D|. -/
namespace RamaLateral

def V (M : Nat) (D : Int) : Nat := max M D.natAbs

theorem coste {M M' k : Nat} {D D' t : Int}
    (p : 2 * D' = (k : Int) * D + t)
    (a : M' ≤ k * M) (b : t.natAbs ≤ M') :
    V M D * M' ≤ 3 * V M' D' * M := by
  have paso : k * D.natAbs ≤ 3 * V M' D' := by
    calc
      k * D.natAbs = ((k : Int) * D).natAbs := by rw [Int.natAbs_mul,Int.natAbs_natCast]
      _ = (2 * D' - t).natAbs := by rw [p]; simp
      _ ≤ (2 * D').natAbs + t.natAbs := Int.natAbs_sub_le _ _
      _ ≤ 3 * V M' D' := by
        rw [Int.natAbs_mul]
        change 2 * D'.natAbs + t.natAbs ≤ _
        unfold V
        omega
  by_cases h : M ≤ D.natAbs
  · rw [V,Nat.max_eq_right h]
    calc
      D.natAbs * M' ≤ D.natAbs * (k * M) := Nat.mul_le_mul_left _ a
      _ = (k * D.natAbs) * M := by ac_rfl
      _ ≤ 3 * V M' D' * M := Nat.mul_le_mul_right _ paso
  · rw [V,Nat.max_eq_left (by omega),Nat.mul_comm M]
    apply Nat.mul_le_mul_right
    unfold V
    omega

/-- M, M' son los máximos tras eliminar un mismo denominador q.
    a, a' representan las potencias de tres correspondientes al nivel. -/
theorem actualiza {q a a' B C : Nat} {D D' : Int}
    (hb : B=0 ∨ B=1) (hc : C=0 ∨ C=1)
    (h : 3^B * a' = 3^C * a)
    (p : 2 * D' = ((3^C : Nat) : Int) * D + ((C : Int) * q - (B : Int) * a')) :
    V (max q a) D * max q a' ≤ 3 * V (max q a') D' * max q a := by
  apply coste p
  · rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp at * <;> omega
  · rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp <;> omega

theorem acuerdo {M k : Nat} {D D' : Int} (h : M ≤ D.natAbs)
    (p : 2 * D' = (k : Int) * D) :
    k * V M D ≤ 2 * V M D' := by
  rw [V,Nat.max_eq_right h,← Int.natAbs_natCast k,← Int.natAbs_mul,← p,Int.natAbs_mul]
  exact Nat.mul_le_mul_left 2 (Nat.le_max_right _ _)

inductive Trayecto : Nat → Nat → Nat → Nat → Nat → Prop where
  | inicio {v m : Nat} : 0<m → m≤v → Trayecto 0 0 0 v m
  | agrega {i w r v m v' m' b e : Nat} : Trayecto i w r v m → 0<m' →
      3^b * v * m' ≤ 2 * 6^e * v' * m →
      Trayecto (i+1) (w+b) (r+e) v' m'

theorem no_comun {M M' v v' b : Nat} (hb : b=0 ∨ b=1)
    (h : v * M' ≤ 3 * v' * M) :
    3^b * v * M' ≤ 2 * 6^1 * v' * M := by
  rcases hb with rfl | rfl <;> simp only [Nat.pow_zero,Nat.pow_one,Nat.one_mul,Nat.mul_assoc] at * <;> omega

theorem acumulado {i w r v m : Nat} (p : Trayecto i w r v m) :
    0 < m ∧ 3^w * m ≤ 2^i * 6^r * v := by
  induction p with
  | inicio h u => exact ⟨h,by simpa⟩
  | @agrega i w r v m v' m' b e _ h s ih =>
    refine ⟨h,Nat.le_of_mul_le_mul_right ?_ ih.1⟩
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_add]
    calc
      _ = (3^w * m) * (3^b * m') := by ac_rfl
      _ ≤ (2^i * 6^r * v) * (3^b * m') := Nat.mul_le_mul_right _ ih.2
      _ = (2^i * 6^r) * (3^b * v * m') := by ac_rfl
      _ ≤ (2^i * 6^r) * (2 * 6^e * v' * m) := Nat.mul_le_mul_left _ s
      _ = _ := by simp only [Nat.pow_one]; ac_rfl

theorem sincroniza {i w r m : Nat} (p : Trayecto i w r m m) :
    3^w ≤ 2^i * 6^r :=
  Nat.le_of_mul_le_mul_right (acumulado p).2 (acumulado p).1

#print axioms coste
#print axioms actualiza
#print axioms acuerdo
#print axioms no_comun
#print axioms sincroniza
end RamaLateral
