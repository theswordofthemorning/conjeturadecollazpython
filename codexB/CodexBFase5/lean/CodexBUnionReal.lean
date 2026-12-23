import CodexBMinimoCompleto

/- Codex B · El nombre que deja de ser mínimo se reúne bajo
   el techo nuevo con el propio vértice recién incorporado. -/
namespace CodexBUnionReal
open Salidas CodexBComponente CodexBListaCompleta CodexBBalanceReal
open CodexBPrimerExceso CodexBCima CodexBFila CodexBRecorrido
open CodexBComponenteAbierta CodexBPermanencia CodexBVuelta
variable {x y z b n : ℕ}

def K (b : ℕ) := ∑ x∈bajas b, x
def J (x : ℕ) := if x%2=1 ∧ x%3≠2 then K (cima x-1) else 0

theorem cruza (u : Une (b+1) x y) (h : ¬Une b x y) : Une (b+1) x (b+1) := by
  by_contra r
  have g {a c : ℕ} (f : Une (b+1) x a) (w : Ruta (b+1) a c) : Ruta b a c := by
    obtain ⟨i,e,p⟩ := w
    refine ⟨i,e,?_⟩
    intro j l
    have v := p j l
    by_contra! t
    have y' : Ruta (b+1) a (b+1) :=
      ⟨j,by omega,fun k q=>p k (q.trans l)⟩
    exact r (f.trans y'.une)
  apply h
  have k := u
  obtain ⟨z,p,q⟩ := u
  exact ⟨z,g (.refl k.lados.1) p,g k q⟩

theorem union (d : Pierde b x) : Une (b+1) x (b+1) := by
  have f : ∃ y, 0<y ∧ y<x ∧ Une (b+1) x y := by
    by_contra! t
    exact d.2 ⟨d.1.1,d.1.2.1.trans (Nat.le_succ b),t⟩
  obtain ⟨y,p,q,u⟩ := f
  exact cruza u (d.1.2.2 _ p q)

theorem unico (d : Pierde b x) : K b=x := by
  have h : bajas b={x} := by
    ext y
    rw [CodexBBalanceReal.baja,Finset.mem_singleton]
    exact ⟨fun w=>CodexBBalanceReal.unico w d,fun e=>e ▸ d⟩
  simp [K,h]

theorem cero (h : ¬Fusion b) : K b=0 := by
  have u : bajas b=∅ := by
    ext x
    simp only [CodexBBalanceReal.baja,Finset.notMem_empty,iff_false]
    exact fun d=>h ((cuando b).mp ⟨x,d⟩)
  simp [K,u]

theorem formula (a : Admite x) (e : cima x=b+1) : J x=K b := by
  unfold Admite at a
  rw [J,ite_eq_left a,e,Nat.add_sub_cancel]

theorem clasifica (a : Admite x) (e : cima x=b+1) :
    (Vuelta (fila x) ∧ J x=0) ∨ (¬Vuelta (fila x) ∧ Pierde b (J x)) := by
  have g := CodexBTechoFisico.altura (retiro a e)
  have v : fila x=(b+1)/2 := by rw [fila,e]
  rw [formula a e,v]
  by_cases h : Vuelta ((b+1)/2)
  · exact .inl ⟨h,cero (fun m=>m.2 h)⟩
  obtain ⟨y,p⟩ := (cuando b).mpr ⟨g,h⟩
  exact .inr ⟨h,by rw [unico p];exact p⟩

theorem pierna (h : Admite x) (l : 0<J x) : Pierde (cima x-1) (J x) := by
  have e := (es_cima h.1).1
  exact ((clasifica h (b:=cima x-1) (by omega)).resolve_left (fun u=>by omega)).2

theorem mismo (p : Admite x) (l : 0<J x) :
    Admite (J x) ∧ Une (cima x) x (J x) := by
  have d := pierna p l
  have v := (es_cima p.1).1
  have u := union d
  rw [Nat.sub_add_cancel (by omega : 1≤cima x)] at u
  obtain ⟨i,e,c⟩ := hasta (por_primera (correcta x).1
    (b:=cima x-1) (by omega))
  have r : Ruta (cima x) x (cima x) := by
    refine ⟨i,e,?_⟩
    intro k t
    rcases t.eq_or_lt with h|h
    · rw [h,e]
    exact (c k h).trans (by omega)
  exact ⟨admite d.1,r.une.trans u.sim⟩

theorem inyectiva (p : Admite x) (q : Admite y) (l : 0<J x) (e : J x=J y) :
    x=y := by
  have d := pierna p l
  rw [e] at d
  have f := una d (pierna q (e ▸ l))
  have g := (es_cima p.1).1
  have h := (es_cima q.1).1
  exact CodexBCima.inyectiva p q (by unfold fila;omega)

end CodexBUnionReal

#print axioms CodexBUnionReal.union
#print axioms CodexBUnionReal.clasifica
#print axioms CodexBUnionReal.mismo
#print axioms CodexBUnionReal.inyectiva
