import CodexBParejaDeCadaV

/- Codex B · Un grupo se representa por una V que conserva exactamente
   todos los destinos comunes. La operación compone grupos aunque las
   reuniones se produzcan a horas diferentes. -/
namespace CodexBUnionDeV
open IgualdadIdentitaria CodexBVertice CodexBPrimeraV
open CodexBVRepetidas CodexBParejaDeCadaV
open scoped Classical
variable {x y z v w t a b d e : ℕ} {S R : List ℕ}

def Va (x y : ℕ) := ∃ i, camino i x=y
def Junta (x y v : ℕ) := EsV v ∧ ∀ t, Va v t ↔ Va x t ∧ Va y t
def Grupo (S : List ℕ) (v : ℕ) := EsV v ∧ ∀ t, Va v t ↔ ∀ x∈S, Va x t

theorem aqui (x : ℕ) : Va x x := ⟨0,rfl⟩

theorem sigue (h : Va x y) (u : Va y z) : Va x z := by
  obtain ⟨i,t⟩ := h
  obtain ⟨j,r⟩ := u
  exact ⟨i+j,by rw [camino_suma,t,r]⟩

theorem identidad (h : Va x y) : Identicos x y := by
  obtain ⟨i,t⟩ := h
  exact ⟨i,0,t⟩

theorem Junta.ambos (r : Junta x y v) : Va x v ∧ Va y v := (r.2 _).mp (aqui _)

theorem Junta.iguales (r : Junta x y v) : Identicos x y :=
  identicos_trans (identidad r.ambos.1) (identicos_symm (identidad r.ambos.2))

theorem suficiente (h : EsV v) (r : Va x v) (s : Va y v)
    (g : ∀ t, Va x t → Va y t → Va v t) : Junta x y v :=
  ⟨h,fun t=>⟨fun p=>⟨sigue r p,sigue s p⟩,fun p=>g t p.1 p.2⟩⟩

theorem posterior (c : camino d x=v) (l : d≤e) : Va v (camino e x) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨i,by rw [camino_suma,c]⟩

theorem primera (h : EsV v) (r : camino d x=v) (s : camino e y=v)
    (u : Unico x y d e) : Junta x y v := by
  apply suficiente h ⟨d,r⟩ ⟨e,s⟩
  rintro t ⟨i,f⟩ ⟨j,g⟩
  by_cases a : d ≤ i
  · exact f ▸ posterior r a
  by_cases b : e≤j
  · exact g ▸ posterior s b
  exact (a ((u i (by omega) j (by omega) (f.trans g.symm)).1.ge)).elim

theorem vecinos (p : 0<a) : Junta (par a) (par a+1) (V a) :=
  primera (by unfold V EsV;omega) (encuentro a).1 (encuentro a).2
    (CodexBParejaDeCadaV.primera p)

theorem dosV (q : ℕ) : Junta (CodexBOchoPasos.A q) (CodexBOchoPasos.B q)
    (CodexBOchoPasos.centro q) :=
  primera (by unfold CodexBOchoPasos.centro EsV;omega) (CodexBOchoPasos.ocho q).1
    (CodexBOchoPasos.ocho q).2.1 (CodexBOchoPasos.ocho q).2.2

theorem bifurca (q : x≠y) (r : paso x=paso y) : EsV (paso x) := by
  unfold EsV paso at *
  split_ifs at * <;> omega

theorem existe (g : EsV x) (h : EsV y) (p : Identicos x y) : ∃ v, Junta x y v := by
  have f : ∃ i, Va y (camino i x) := by
    obtain ⟨i,j,s⟩ := p
    exact ⟨i,j,s.symm⟩
  let d := Nat.find f
  have a : Va y (camino d x) := Nat.find_spec f
  have b (i : ℕ) (r : Va y (camino i x)) : d ≤ i := Nat.find_min' f r
  refine ⟨camino d x,suficiente ?_ ⟨d,rfl⟩ a ?_⟩
  · obtain ⟨j,t⟩ := a
    cases j with
    | zero => rw [←t];exact h
    | succ j =>
      cases e : d with
      | zero => exact g
      | succ k =>
        rw [e,camino_mas_uno,camino_mas_uno] at t
        apply bifurca _ t.symm
        intro r
        have := b k ⟨j,r.symm⟩
        omega
  rintro t ⟨i,l⟩ r
  rw [←l] at r ⊢
  exact posterior rfl (b i r)

theorem enlace (g : EsV x) (h : EsV y) : (∃ v, Junta x y v) ↔ Identicos x y :=
  ⟨fun ⟨_,p⟩=>p.iguales,existe g h⟩

theorem Junta.par (f : Junta x y v) : Grupo [x,y] v := by
  refine ⟨f.1,fun t=>?_⟩
  rw [f.2]
  simp

theorem une (p : Grupo S v) (q : Grupo R w) (g : Junta v w z) :
    Grupo (S++R) z := by
  refine ⟨g.1,fun t=>?_⟩
  rw [g.2,p.2,q.2]
  simp only [List.mem_append]
  exact ⟨fun c x h=>h.elim (c.1 x) (c.2 x),fun h=>
    ⟨fun x b=>h x (.inl b),fun x b=>h x (.inr b)⟩⟩

theorem reemplaza (g : Grupo S v) (p : x∈S) (w : ℕ) : Identicos x w ↔ Identicos v w := by
  have e := identidad ((g.2 v).mp (aqui _) x p)
  exact ⟨identicos_trans (identicos_symm e),identicos_trans e⟩

end CodexBUnionDeV
#print axioms CodexBUnionDeV.primera
#print axioms CodexBUnionDeV.vecinos
#print axioms CodexBUnionDeV.dosV
#print axioms CodexBUnionDeV.enlace
#print axioms CodexBUnionDeV.une
#print axioms CodexBUnionDeV.reemplaza
