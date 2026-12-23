import CodexBOrdenDeUnion

/- Codex B · Cualquier lista finita no vacía de vértices se reduce
   a una sola V exactamente cuando los vértices comparten identidad.
   La elección numérica puede fijarse independientemente del orden. -/
namespace CodexBListaDeV
open CodexBUnionDeV CodexBOrdenDeUnion CodexBVertice IgualdadIdentitaria
open scoped Classical
variable {x y z v w : ℕ} {S R : List ℕ}

def Unida (S : List ℕ) := ∀ x∈S, ∀ y∈S, Identicos x y
def Nombre (S : List ℕ) (v : ℕ) := Grupo S v ∧ ∀ w, Grupo S w → v≤w

theorem agrega (g : Grupo S v) (h : Junta x v w) : Grupo (x::S) w := by
  refine ⟨h.1,fun t=>?_⟩
  rw [h.2,g.2]
  simp

theorem junto (g : Grupo S v) : Unida S := by
  intro x a y b
  have e := (g.2 v).mp (aqui _)
  exact identicos_trans (identidad (e x a)) (identicos_symm (identidad (e y b)))

theorem agrupa (s : S≠[]) (p : ∀ x∈S, EsV x) (h : Unida S) :
    ∃ v, Grupo S v := by
  induction S with
  | nil => exact (s rfl).elim
  | cons x S ih =>
    have a := p x (by simp)
    by_cases l : S=[]
    · subst S
      exact ⟨x,a,fun t=>by simp⟩
    have f : ∀ y∈S, y∈x::S := fun _ t=>List.mem_cons_of_mem _ t
    obtain ⟨v,g⟩ := ih l (fun y b=>p y (f y b))
      (fun y b z c=>h y (f _ b) z (f _ c))
    obtain ⟨y,b⟩ := List.exists_mem_of_ne_nil S l
    have e := (reemplaza g b x).mp (h _ (f _ b) _ (by simp))
    obtain ⟨w,u⟩ := existe a g.1 (identicos_symm e)
    exact ⟨w,agrega g u⟩

theorem nombre (h : Grupo S v) : ∃ w, Nombre S w := by
  have a : ∃ i, Grupo S i := ⟨_,h⟩
  exact ⟨Nat.find a,Nat.find_spec a,fun _ g=>Nat.find_min' a g⟩

theorem unica (e : ∀ t, t∈S ↔ t∈R) (h : Nombre S v) (g : Nombre R w) : v=w := by
  have b (i : ℕ) : Grupo S i ↔ Grupo R i := by
    unfold Grupo
    simp only [e]
  exact le_antisymm (h.2 w ((b w).mpr g.1)) (g.2 v ((b v).mp h.1))

theorem comprime (s : S≠[]) (p : ∀ x∈S, EsV x) :
    Unida S ↔ ∃! v, Nombre S v := by
  constructor
  · intro h
    obtain ⟨_,t⟩ := agrupa s p h
    obtain ⟨v,g⟩ := nombre t
    exact ⟨v,g,fun _ q=>unica (fun _=>Iff.rfl) q g⟩
  rintro ⟨_,g,_⟩
  exact junto g.1

theorem mezcla (g : Grupo S v) (h : Grupo R w) : Identicos v w ↔
    ∃! t, Nombre (S++R) t := by
  constructor
  · intro p
    obtain ⟨t,q⟩ := existe g.1 h.1 p
    obtain ⟨z,d⟩ := nombre (une g h q)
    exact ⟨z,d,fun _ q=>unica (fun _=>Iff.rfl) q d⟩
  rintro ⟨t,q,_⟩
  have k := (q.1.2 t).mp (aqui _)
  have a := (g.2 t).mpr (fun x e=>k _ (List.mem_append_left _ e))
  have b := (h.2 t).mpr (fun x e=>k _ (List.mem_append_right _ e))
  exact identicos_trans (identidad a) (identicos_symm (identidad b))

end CodexBListaDeV
#print axioms CodexBListaDeV.agrupa
#print axioms CodexBListaDeV.unica
#print axioms CodexBListaDeV.comprime
#print axioms CodexBListaDeV.mezcla
