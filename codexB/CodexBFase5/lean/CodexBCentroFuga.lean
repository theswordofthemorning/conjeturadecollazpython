import CodexBOrdenPrecio

/- Codex B · En una clase inyectiva hay exactamente un centro
   cuyos incrementos sobreviven a cualquier techo proporcional fijo. -/
namespace CodexBCentroFuga
open Salidas CodexBOrdenPrecio CodexBPermanentePrecio CodexBPrecioTecho
open CodexBEntrada IgualdadIdentitaria CodexBIdentidad CodexBFila
variable {x y z : ℕ}

theorem primero (p : 0<x) : Permanente x ↔ ∀ y, ¬Antes y x := by
  constructor
  · rintro ⟨_,h⟩ y ⟨q,i,j,e,t⟩
    exact h j ⟨y,i,q,e,t⟩
  intro w
  refine ⟨p,?_⟩
  rintro j ⟨y,i,q,e,t⟩
  exact w y ⟨q,i,j,e,t⟩

theorem unico (p : Permanente x) (q : Permanente y) (w : Identicos x y) : x=y := by
  by_contra h
  rcases compara p.1 q.1 w h with a|a
  · exact (primero q.1).mp q x a
  · exact (primero p.1).mp p y a

theorem minimo (p : 0<x) (h : ¬Repite x) : ∃ y, Identicos x y ∧ Permanente y := by
  classical
  obtain ⟨B,t⟩ := cota p h
  let s := insert x ((Finset.range (B+1)).filter (fun z=>Antes z x))
  have mem (z : ℕ) : z∈s ↔ z=x ∨ Antes z x := by
    simp only [s,Finset.mem_insert,Finset.mem_filter,Finset.mem_range]
    exact or_congr Iff.rfl ⟨And.right,fun v=>⟨Nat.lt_succ_iff.mpr (t z v),v⟩⟩
  let f (z : ℕ) := s.filter (fun u=>Antes u z)
  obtain ⟨y,r,g⟩ := s.exists_min_image (fun z=>(f z).card) ⟨x,(mem x).mpr (.inl rfl)⟩
  have ms := (mem y).mp r
  have a : Identicos x y := ms.elim (fun m=>m ▸ identicos_refl x)
    (fun v=>identicos_symm (CodexBOrdenPrecio.clase v))
  have py : 0<y := ms.elim (fun m=>m.symm ▸ p) And.left
  have sub (z : ℕ) (w : Antes z y) : z∈s :=
    (mem z).mpr (.inr (ms.elim (fun m=>m ▸ w) (fun v=>trans w v)))
  refine ⟨y,a,(primero py).mpr ?_⟩
  intro z w
  have b : z∈s := sub z w
  have e := g z b
  apply e.not_gt
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (show f z⊆f y from ?_)).mpr ⟨z,?_,?_⟩
  · intro v v'
    obtain ⟨j,k⟩ := Finset.mem_filter.mp v'
    exact Finset.mem_filter.mpr ⟨j,trans k w⟩
  · exact Finset.mem_filter.mpr ⟨b,w⟩
  · have m := identicos_trans a (identicos_symm (CodexBOrdenPrecio.clase w))
    exact fun n=>irrefl (fun q=>h ((CodexBEntrada.clase m).mpr q))
      (Finset.mem_filter.mp n).2

theorem representante (p : 0<x) (h : ¬Repite x) :
    ∃! y, Identicos x y ∧ Admite y ∧ Crece y := by
  obtain ⟨y,a,b⟩ := minimo p h
  refine ⟨y,⟨a,admite b,grande b⟩,?_⟩
  rintro z ⟨u,f,g⟩
  exact unico ((equivalencia (by have := f.1;omega)).mp g) b
    (identicos_trans (identicos_symm u) a)

theorem criterio : (∃ x, 0<x ∧ ¬Repite x) ↔ ∃ y, Admite y ∧ Crece y := by
  constructor
  · rintro ⟨x,p,h⟩
    obtain ⟨y,_,b⟩ := minimo p h
    exact ⟨y,admite b,grande b⟩
  rintro ⟨y,g,a⟩
  have p : 0<y := by have := g.1;omega
  exact ⟨y,p,fuga.mpr (escapa ((equivalencia p).mp a))⟩

end CodexBCentroFuga

#print axioms CodexBCentroFuga.minimo
#print axioms CodexBCentroFuga.representante
#print axioms CodexBCentroFuga.criterio
