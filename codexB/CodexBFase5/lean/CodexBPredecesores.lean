import CodexBOrdenLocal

/- Codex B · Si un centro no está en una vuelta de la segunda regla
   y tiene anterior, se llega a él desde uno estrictamente mejor
   por precio. La cantidad de mejoras posibles es finita. -/
namespace CodexBPredecesores
open Filter Salidas CodexBEntorno CodexBCima CodexBEntrada CodexBRecorrido CodexBFila
open CodexBProyectar CodexBArbolCima CodexBPrimerExceso CodexBCadenas
open CodexBLimiteL CodexBOrdenPrecio CodexBPermanentePrecio CodexBInversaLocal
open CodexBOrdenLocal CodexBPeriodoLocal
variable {x y z b X Y Z p H A a i k : ℕ}

def Regresa (x : ℕ) := ∃ k, limite^[k+1] x=x
noncomputable def rango (x : ℕ) := {y | Antes y x}.ncard

theorem baja (g : Antes y x) (p : 0<x) (u : ¬Repite x) : rango y<rango x := by
  obtain ⟨B,h⟩ := CodexBOrdenPrecio.cota p u
  have t : Set.Finite {z | Antes z x} :=
    (Set.finite_Iic B).subset (fun z w=>h z w)
  apply Set.ncard_lt_ncard _ t
  have v : {z | Antes z y}⊆{z | Antes z x} := fun _ w=>trans w g
  have a : ¬Repite y := fun w=>u ((CodexBEntrada.clase (CodexBOrdenPrecio.clase g)).mp w)
  exact (Set.ssubset_iff_of_subset v).mpr ⟨y,g,irrefl a⟩

theorem si_ciclo (p : Admite x) (w : Repite x) : Regresa x := by
  obtain ⟨_,j,h,r⟩ := exacto_local p w
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact ⟨k,(iterada x _).a_menudo (r.mono (fun _ e=>e.1.2.1)).frequently⟩

theorem avanza (t : Tramo k Z Y) (l : cima Y=k+1) (m : cima Y≤b) (u : L Y=X) :
    ∃ i, L^[i+1] Z=X ∧ ∀ j < i+1, cima (L^[j] Z)≤b := by
  obtain ⟨i,e,g⟩ := t
  refine ⟨i,by rw [Function.iterate_succ_apply',e,u],?_⟩
  intro j r
  rcases Nat.lt_or_eq_of_le (by omega : j ≤ i) with v|rfl
  · exact (g j v).trans (by omega)
  rwa [e]

theorem previo_menor (p : Admite x) (f : ¬Regresa x) (r : ¬Permanente x) :
    ∃ z, Admite z ∧ Antes z x ∧ ∃ n, limite^[n] z=x := by
  have s : ¬Repite x := fun w=>f (si_ciclo p w)
  have px : 0<x := by have := p.1;omega
  obtain ⟨C,j,t⟩ := acotado px r
  obtain ⟨X,b,H,y,A,a,u,_,g,h,l,v⟩ := CodexBBaseLocal.fuga p s C
    (P:=fun z=>¬Activo (C*z) z) (t C le_rfl)
  obtain ⟨Y,q,e,d⟩ := anterior u (Nat.le_mul_of_pos_left _ j) v
  have m := d.trans l
  obtain ⟨k,o⟩ := Nat.exists_eq_succ_of_ne_zero
    (by have := (es_cima q.1).1;omega : cima Y≠0)
  rcases dos_casos q o with ⟨_,w⟩|⟨Z,z,c,w⟩
  · rw [e] at w
    obtain ⟨i,n,f'⟩ := avanza w o m e
    exact (f ⟨i,lleva g h h u n f'⟩).elim
  rw [e] at c
  have pz := CodexBPrimerExceso.admisible (show Activo k Z from ⟨_,z⟩)
  obtain ⟨i,n,f'⟩ := avanza w o m e
  have az := (unidos_tramo (s:=b+1) pz (show Tramo b Z X from ⟨_,n,f'⟩)).mpr h.zona
  obtain ⟨z',_,b'⟩ := proyecta g az
  exact ⟨z',b'.admite.mp pz,menor g h b' c pz,_,lleva g h b' pz n f'⟩

end CodexBPredecesores

#print axioms CodexBPredecesores.baja
#print axioms CodexBPredecesores.si_ciclo
#print axioms CodexBPredecesores.previo_menor
