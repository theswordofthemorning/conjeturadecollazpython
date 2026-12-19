import HuecosFases

/-!
  Se leen las dos fases justo una entrada antes del solape. Las cinco
  cuentas sólo usan 15 × 15 posibilidades. El desplazamiento anterior
  permuta las fases.
-/
namespace Baile.Solape
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}
open PuenteFases (F referencia)
variable {u v z h l : ℕ}

def cruces (i v : ℕ) : Finset (ℕ × ℕ) :=
  (fases ×ˢ fases).filter (fun p => cruce v (referencia i p.1) p.2)

theorem par {p : ℕ × ℕ} :
    p∈cruces i v ↔ p.1∈fases ∧ p.2∈fases ∧ cruce v (referencia i p.1) p.2 := by
  simp only [cruces,mem_filter,mem_product,and_assoc]

theorem giraT (hi : a∈fases) (hj : b∈fases)
    (he : referencia i a=referencia i b) : a=b := by
  induction i generalizing a b with
  | zero => exact he
  | succ i ih => exact inyectiva _ hi _ hj (ih (vueltas.2 _ hi) (vueltas.2 _ hj) he)

theorem inversa (ha : a∈fases) (i : ℕ) : ∃ b∈fases, referencia i b=a := by
  induction i with
  | zero => exact ⟨a,ha,rfl⟩
  | succ i ih =>
    obtain ⟨b,hb,h⟩ := ih
    obtain ⟨c,hc,rfl⟩ := anterior b hb
    exact ⟨c,hc,h⟩

theorem numera (i v : ℕ) : #(cruces i v)=#(cruces 0 v) := by
  apply card_bij (fun p _ => (referencia i p.1,p.2))
  · intro p hp
    obtain ⟨ha,hb,h⟩ := par.mp hp
    exact par.mpr ⟨cerrada ha i,hb,h⟩
  · intro p hp q hq e
    exact Prod.ext (giraT (i:=i) (par.mp hp).1 (par.mp hq).1 (congrArg Prod.fst e))
      (Prod.mk.inj e).2
  intro p hp
  obtain ⟨ha,hb,h⟩ := par.mp hp
  obtain ⟨b,hb',he⟩ := inversa ha i
  refine ⟨(b,p.2),par.mpr ⟨hb',hb,?_⟩,Prod.ext he rfl⟩
  change cruce v (referencia i b) p.2
  rw [he]
  exact h

def prueba (v : ℕ) : Finset (ℕ × ℕ) :=
  (fases ×ˢ fases).filter (fun p => F p.2%2^v=F p.1%2^v ∧
    F p.2%2^(v+1)≠F p.1%2^(v+1) ∧ p.1%2≠p.2%2)

theorem igual_cuenta (v : ℕ) : cruces 0 v=prueba v := by
  ext
  simp [par,prueba,referencia,cruce,ajuste,and_assoc]

set_option maxHeartbeats 2500000 in
theorem tabla : #(cruces 0 1)=24 ∧ #(cruces 0 2)=14 ∧ #(cruces 0 3)=8 ∧
    #(cruces 0 4)=6 ∧ #(cruces 0 5)=2 := by
  simp only [igual_cuenta]
  decide +kernel

#print axioms par
#print axioms giraT
#print axioms inversa
#print axioms numera
#print axioms igual_cuenta
#print axioms tabla
end
end Baile.Solape
