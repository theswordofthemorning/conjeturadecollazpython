import CodexBCaminoReal

/- Codex B · En un techo b se dejan solo las flechas de J
   cuya primera cima ya entró. En cada componente queda un camino
   sin repeticiones desde su mínimo y vueltas disjuntas del camino. -/
namespace CodexBCorteReal
open CodexBComponente CodexBListaCompleta CodexBCaminoReal CodexBUnionReal
open CodexBComponenteAbierta CodexBFila CodexBCima CodexBImagenReal Finset
variable {x y z b c i j : ℕ}

def paso (b x : ℕ) := if cima x≤b then J x else 0
def Cerrado (b x : ℕ) := ∃ k, (paso b)^[k+1] x=x

theorem datos_paso (p : 0<paso b x) :
    Admite x ∧ Admite (paso b x) ∧ Une b x (paso b x) ∧ ¬Libre b (paso b x) := by
  have f : cima x≤b := by by_contra v;simp [paso,v] at p
  rw [paso,ite_eq_left f] at p ⊢
  have q := origen p
  obtain ⟨a,t⟩ := CodexBUnionReal.mismo q p
  have h := pierna q p
  have v := (es_cima q.1).1
  exact ⟨q,a,t.abre f,fun g=>h.2 (g.desciende (by have := t.lados.2;omega) (by omega))⟩

theorem previo (q : Admite x) (l : x≤b) :
    ¬Libre b x ↔ ∃ y, paso b y=x := by
  have p : 0<x := by have := q.1;omega
  constructor
  · induction b, l using Nat.le_induction with
    | base => exact fun u=>False.elim (u (nace q))
    | succ b _ ih =>
      intro v
      by_cases a : Libre b x
      · obtain ⟨y,_,e,t⟩ := de_baja ⟨a,v⟩
        exact ⟨_,by rw [paso,ite_eq_left e.le,t]⟩
      obtain ⟨y,e⟩ := ih a
      have f : cima y≤b := by by_contra g;simp [paso,g] at e;omega
      exact ⟨y,by rw [paso,ite_eq_left (f.trans (Nat.le_succ b)),←e,paso,ite_eq_left f]⟩
  rintro ⟨y,rfl⟩
  exact (datos_paso p).2.2.2

theorem inyectiva (p : 0<paso b x) (h : paso b x=paso b y) : x=y := by
  unfold paso at p h
  split_ifs at p h <;> first | exact cancela p h | omega

theorem traza (q : 0< (paso b)^[i] x) (l : x≤b) : Une b x ((paso b)^[i] x) := by
  induction i with
  | zero => exact .refl l
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at q ⊢
    obtain ⟨a,_,t,_⟩ := datos_paso q
    exact (ih (by have := a.1;omega)).trans t

theorem simple (u : Libre b z) (h : 0< (paso b)^[i] z)
    (e : (paso b)^[i] z=(paso b)^[j] z) : i=j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Function.iterate_succ_apply'] at e
      exact ((previo (admite u) u.2.1).mpr ⟨_,e.symm⟩ u).elim
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at h e
    cases j with
    | zero => exact ((previo (admite u) u.2.1).mpr ⟨_,e⟩ u).elim
    | succ j =>
      rw [Function.iterate_succ_apply'] at e
      have f := (datos_paso h).1.1
      exact congrArg Nat.succ (ih (by omega) (inyectiva h e))

theorem antepasado (q : Admite x) (l : x≤b) (w : ¬Cerrado b x) :
    ∃ z, Libre b z ∧ ∃ i, (paso b)^[i] z=x := by
  classical
  let S := (range (b+1)).filter (fun y=>Admite y ∧ ∃ i, (paso b)^[i] y=x)
  have v : x∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),q,0,rfl⟩
  by_contra! h
  have k : S⊆S.image (paso b) := by
    intro y m
    obtain ⟨r,a,i,t⟩ := mem_filter.mp m
    obtain ⟨z,e⟩ := (previo a (Nat.le_of_lt_succ (mem_range.mp r))).mp
      (fun u=>h y u i t)
    have f := datos_paso (show 0<paso b z by have := a.1;omega)
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le f.2.2.1.lados.1),
      f.1,i+1,by rw [Function.iterate_succ_apply,e,t]⟩,e⟩
  have d := eq_of_subset_of_card_le k card_image_le
  have m := mem_image_of_mem (paso b) v
  rw [←d] at m
  obtain ⟨_,_,i,f⟩ := mem_filter.mp m
  exact w ⟨i,by rw [Function.iterate_succ_apply,f]⟩

theorem camino (q : Admite x) (l : x≤b) :
    ¬Cerrado b x ↔ ∃! i, (paso b)^[i] (raiz b x)=x := by
  have p : 0<x := by have := q.1;omega
  obtain ⟨a,g⟩ := datos p l
  constructor
  · intro w
    obtain ⟨z,u,i,f⟩ := antepasado q l w
    have t := traza (show 0< (paso b)^[i] z by omega) u.2.1
    rw [f] at t
    have e := unico u a (t.trans g.sim)
    rw [e] at f
    exact ⟨_,f,fun j y=>simple a (y.symm ▸ p) (y.trans f.symm)⟩
  rintro ⟨i,f,t⟩ ⟨k,r⟩
  have := t (k+1+i) (by dsimp only;rw [Function.iterate_add_apply,f,r])
  omega

end CodexBCorteReal

#print axioms CodexBCorteReal.previo
#print axioms CodexBCorteReal.datos_paso
#print axioms CodexBCorteReal.simple
#print axioms CodexBCorteReal.camino

