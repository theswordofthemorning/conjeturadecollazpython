import DescensosPiloto

/- Plazo uniforme dado el certificado de cobertura. La hipótesis "fila"
   es exactamente lo que se coteja fuera del núcleo para t < 2^32. -/
namespace DescensosPiloto
open Salidas Reinicios
set_option exponentiation.threshold 600
variable {j t x : Nat}

/- La misma inducción de Cota.techo con el extremo izquierdo del piloto. -/
theorem techo (hx : ∀ i ≤ j, 212383 ≤ iterar i x) :
    2^j * 212383^(peso j x) * iterar j x ≤ 637150^(peso j x) * x := by
  induction j generalizing x with
  | zero => simp [peso,iterar]
  | succ j ih =>
    have pl : 212383 ≤ x := hx 0 (Nat.zero_le _)
    have un : 2 * 212383^(x%2) * T x ≤ 637150^(x%2) * x := by
      unfold T
      rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> simp <;> omega
    have prev := ih (x:=T x) (fun i hi => hx (i+1) (Nat.succ_le_succ hi))
    rw [peso, iterar, Nat.pow_succ, Nat.pow_add, Nat.pow_add]
    calc
      _ = (2*212383^(x%2)) * (2^j*212383^(peso j (T x))*iterar j (T x)) := by ac_rfl
      _ ≤ (2*212383^(x%2)) * (637150^(peso j (T x))*T x) := Nat.mul_le_mul_left _ prev
      _ = 637150^(peso j (T x)) * (2*212383^(x%2)*T x) := by ac_rfl
      _ ≤ 637150^(peso j (T x)) * (637150^(x%2)*x) := Nat.mul_le_mul_left _ un
      _ = _ := by ac_rfl

def limite (j : Nat) := 4961*j/7863

def separa (j : Nat) :=
  decide (637150^limite j < 2^j*212383^limite j)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem comprobacion : (List.range 502).all (fun j => j==0 || separa j) = true := by
  decide +kernel

theorem descenso_base (hg : 212383 ≤ x) (hj : 0 < j) (ha : j≤501)
    (hw : peso j x ≤ limite j) : ∃ i ≤ j, iterar i x < x := by
  have e := List.all_eq_true.mp comprobacion j (List.mem_range.mpr (by omega))
  have h : 637150^limite j < 2^j*212383^limite j := by
    rw [Bool.or_eq_true,beq_iff_eq] at e
    exact of_decide_eq_true (e.resolve_left (by omega))
  apply Classical.byContradiction
  intro hn
  have no (i : Nat) (hi : i≤j) : x ≤ iterar i x :=
    Nat.le_of_not_lt fun f => hn ⟨i,hi,f⟩
  have a := techo (j:=j) (x:=x) fun i hi =>
    Nat.le_trans (by omega) (no i hi)
  have b := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left _ (no j (Nat.le_refl _))) a)
      (by omega : 0<x)
  have c := Nat.mul_le_mul b
    (Nat.pow_le_pow_left (by decide : 212383≤637150) (limite j-peso j x))
  rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,Nat.add_sub_of_le hw] at c
  exact Nat.not_le_of_lt h c

theorem descenso (hj : 0 < j) (ha : j≤501)
    (hw : peso j (P t) ≤ limite j) : ∃ i ≤ j, iterar i (P t) < P t :=
  descenso_base (by unfold P; omega) hj ha hw

def fila (t : Nat) : Prop :=
  (∃ j, 16≤j ∧ j≤389 ∧ peso j (P t) ≤ limite j) ∨ (∃ j, (t,j) ∈ datos)

theorem eleva (ha : j≤501) (t q : Nat) :
    P (t+2^485*q) = P t+2^j*(2^(501-j)*(9*q)) := by
  rw [←Nat.mul_assoc (2^j),←Nat.pow_add,Nat.add_sub_of_le ha]
  unfold P
  have e : 589824*2^485 = 2^501*9 := by decide
  rw [Nat.mul_add,Nat.add_assoc,←Nat.mul_assoc 589824,e,Nat.mul_assoc]

theorem plazo (ht : fila t) (q : Nat) :
    ∃ i ≤ 501, iterar i (P (t+2^485*q)) < P (t+2^485*q) := by
  rcases ht with ⟨j,hj,ha,hw⟩|⟨j,hj⟩
  · have g : peso j (P (t+2^485*q)) ≤ limite j := by
      rw [eleva (j:=j) (by omega),(alzar _ _ _).2]
      exact hw
    obtain ⟨i,hi,e⟩ := descenso (by omega) (by omega) g
    exact ⟨i,by omega,e⟩
  · obtain ⟨hl,ha,_⟩ := of_decide_eq_true (List.all_eq_true.mp calculo _ hj)
    have g := (familias hj (2^(501-j)*q)).2
    rw [← Nat.mul_assoc (2^(j-16)),←Nat.pow_add,show j-16+(501-j)=485 by omega] at g
    exact ⟨j,ha,g⟩

def primer (n : Nat) : Nat → Nat → Bool
  | 0, y => decide (y<n)
  | i+1, y => decide (n≤y) && primer n i (T y)

theorem significado {n i y : Nat} (h : primer n i y=true) :
    iterar i y < n ∧ ∀ k<i, n ≤ iterar k y := by
  induction i generalizing y with
  | zero => exact ⟨of_decide_eq_true h,fun k hk => by omega⟩
  | succ i ih =>
    rw [primer,Bool.and_eq_true,decide_eq_true_eq] at h
    have a := ih h.2
    refine ⟨a.1,?_⟩
    intro k hk
    cases k with
    | zero => exact h.1
    | succ k => exact a.2 k (by omega)

set_option maxRecDepth 5000 in
theorem ajustado :
    iterar 501 (P 1744070623) < P 1744070623 ∧
      ∀ k<501, P 1744070623 ≤ iterar k (P 1744070623) := by
  apply significado
  decide +kernel

#print axioms descenso
#print axioms plazo
#print axioms ajustado
end DescensosPiloto
