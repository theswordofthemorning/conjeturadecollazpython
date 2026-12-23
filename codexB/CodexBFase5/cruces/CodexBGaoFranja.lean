import CodexBVentanaMitad
import CodexBUveReal

/- Codex B · Comparación entre el tiempo de C, el número de divisiones
   y el tiempo del atajo T, incluso si la última operación fue impar. -/
namespace CodexBGaoFranja
open Salidas Reinicios IgualdadIdentitaria CodexBSincronia CodexBDesfaseFranja
open CodexBBalanceDoble CodexBFaseRaiz CodexBFranjaFase CodexBVRepetidas
variable {n x y k l R : ℕ}

def mitades (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => mitades x k + if camino k x%2=0 then 1 else 0

def Alineados (x y : ℕ) := ∃ k, camino k x=camino k y ∧ mitades x k=mitades y k

theorem divide (x k : ℕ) : iterar (mitades x k+1) x=T (camino k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mitades,camino_mas_uno]
    by_cases v : camino k x%2=0
    · rw [ite_eq_left v,CodexBVisita.paso,ih,paso_par v]
      congr 1
      exact ite_eq_left v
    rw [ite_eq_right v,add_zero,ih,paso_impar (by omega)]
    unfold T
    split_ifs <;> omega

theorem igual (p : camino k x=camino l y) (q : mitades x k=mitades y l) :
    Coinciden x y :=
  ⟨mitades x k+1,by rw [divide,p,q,divide]⟩

theorem exige (h : Alineados x y) : Coinciden x y := by
  obtain ⟨_,u,v⟩ := h
  exact igual u v

theorem ambos (R : ℕ) :
    ¬Raro (fun n=>R<n ∧ Identicos n 1 ∧ ∀ y, y≤n+R → n≤y+R →
      Identicos y 1 ∧ Coinciden n y ∧ ¬Alineados (2*n+1) (2*y) ∧
      ¬Alineados (V n) (2*y)) := by
  intro h
  apply inevitable R
  apply h.menor
  intro i t
  obtain ⟨p,c,g⟩ := completa t
  refine ⟨p,c,fun y l k=>?_⟩
  obtain ⟨b,u,v,w⟩ := g y l k
  exact ⟨b,u,mt exige v,mt exige w⟩

theorem vecinos :
    ¬Raro (fun x=>x%2=1 ∧ 1<x ∧ ¬Alineados x (x-1) ∧ ¬Alineados x (x+1)) := by
  intro h
  apply inevitable 1
  apply (h.restringe (by decide : 0<2) 1).menor
  intro i t
  have v := t.1.1
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel]
    exact mt exige (separa t i (by omega) (by omega))
  rw [show 2*i+1+1=2*(i+1) by omega]
  exact mt exige (separa t _ (by omega) (by omega))

theorem once : Desfase 1 5 ∧ Coinciden 11 6 ∧
    iterar 10 11=1 ∧ iterar 10 34=1 ∧ iterar 10 6=1 ∧ peso 10 11=peso 10 6 := by
  have a : fase 11=1 := by
    have e : Coinciden 11 1 := ⟨10,by decide⟩
    simp [fase,e]
  have b : ∀ i, i≤5+1 → 5 ≤ i+1 → fase i=1 := by
    intro i p q
    have e : Coinciden i 1 := by
      refine ⟨6,?_⟩
      rcases (show i=4 ∨ i=5 ∨ i=6 by omega) with rfl|rfl|rfl <;> decide
    simp [fase,e]
  refine ⟨⟨⟨by decide,1,abs_one,b⟩,?_⟩,⟨10,by decide⟩,by decide,by decide,by decide,by decide⟩
  change fase 11≠ -fase 5
  rw [a,b 5 (by decide) (by decide)]
  norm_num

end CodexBGaoFranja
#print axioms CodexBGaoFranja.divide
#print axioms CodexBGaoFranja.igual
#print axioms CodexBGaoFranja.ambos
#print axioms CodexBGaoFranja.vecinos
#print axioms CodexBGaoFranja.once
