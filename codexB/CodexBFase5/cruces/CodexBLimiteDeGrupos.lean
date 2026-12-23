import CodexBPruebaPorReferencia

/- Codex B · Qué se pierde al pasar de una lista finita a un conjunto
   infinito de orígenes. El ejemplo sucesor separa los cuantificadores. -/
namespace CodexBLimiteDeGrupos
open CodexBDosRepresentantes CodexBPruebaPorReferencia Function
universe u
variable {X : Type u} {f : X → X} {S : X → Prop} {a b v : X} {L : List X}

def Acotada (f : X → X) (S : X → Prop) (a : X) :=
  ∃ D : ℕ, ∀ x, S x → ∃ i≤D, Llega f x (f^[i] a)

theorem limite (ha : S a) : (∃ t, Comun f S t) ↔ Acotada f S a := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,e⟩ := h a ha
    exact ⟨i,fun x t=>⟨i,Nat.le_refl _,by rw [e];exact h x t⟩⟩
  rintro ⟨d,h⟩
  refine ⟨f^[d] a,fun x g=>?_⟩
  obtain ⟨i,l,e⟩ := h x g
  exact e.trans (avanza _ _ l)

theorem cubre (h : ∀ x∈L, Coincide f a x) :
    ∃ D, Cubre f (fun x=>x∈L) a D D := by
  induction L with
  | nil => exact ⟨0,fun _ g=>(List.not_mem_nil g).elim⟩
  | cons x L ih =>
    obtain ⟨d,t⟩ := ih fun y p=>h y (List.mem_cons_of_mem _ p)
    obtain ⟨v,⟨i,l⟩,⟨j,e⟩⟩ := h x (by simp)
    refine ⟨d+i+j,fun y p=>?_⟩
    rcases List.mem_cons.mp p with rfl|k
    · exact ⟨i,by omega,j,by omega,l.trans e.symm⟩
    exact mono (t _ k) (by omega) (by omega)

theorem finita (p : a∈L) (h : ∀ x∈L, Coincide f a x) :
    ∃ b∈L, Pareja f (fun x=>x∈L) a b ∧
      ∃ v, Resume f (fun x=>x∈L) v ∧ Junta f a b v := by
  obtain ⟨_,r⟩ := cubre h
  obtain ⟨_,_,_,s,b,t,g,q,_⟩ := certificado p r
  exact ⟨b,t,g,_,s,q⟩

theorem comun_clase (h : Coincide f a v) :
    Comun f (Coincide f a) v ↔ ∃ n, f^[n+1] v=v := by
  constructor
  · intro g
    have e := g a ⟨a,aqui _ _,aqui _ _⟩
    have t : Llega f v (f v) := ⟨1,rfl⟩
    obtain ⟨n,w⟩ := g (f v) ⟨_,e.trans t,aqui _ _⟩
    exact ⟨n,by rw [iterate_succ_apply];exact w⟩
  rintro ⟨n,w⟩
  have vuelve (d : ℕ) : Llega f (f^[d] v) v := by
    induction d with
    | zero => exact aqui _ _
    | succ d ih =>
      have e : Llega f (f^[d+1] v) (f^[d] v) := by
        refine ⟨n,?_⟩
        rw [←iterate_add_apply,show n+(d+1)=d+(n+1) by omega,iterate_add_apply,w]
      exact e.trans ih
  obtain ⟨u,⟨i,e⟩,⟨j,t⟩⟩ := h
  intro x g
  obtain ⟨y,⟨k,r⟩,s⟩ := g
  have q : Llega f u v := by rw [←t];exact vuelve _
  have z : Llega f a v := Llega.trans ⟨_,e⟩ q
  obtain ⟨l,b⟩ := z
  apply s.trans
  rcases Nat.le_total k l with p|p
  · rw [←r]
    exact (avanza _ _ p).trans ⟨0,b⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' p
  rw [←r,iterate_add_apply,b]
  exact vuelve _

theorem sucesor (a n : ℕ) : Nat.succ^[n] a=a+n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih];omega

theorem ejemplo :
    (∀ a b : ℕ, Coincide Nat.succ a b) ∧
      ¬∃ v, Comun Nat.succ (fun _=>True) v := by
  constructor
  · exact fun a b=>⟨a+b,⟨b,sucesor a b⟩,⟨a,by rw [sucesor,Nat.add_comm]⟩⟩
  rintro ⟨v,g⟩
  obtain ⟨d,e⟩ := g (v+1) trivial
  rw [sucesor] at e
  omega

end CodexBLimiteDeGrupos
#print axioms CodexBLimiteDeGrupos.limite
#print axioms CodexBLimiteDeGrupos.cubre
#print axioms CodexBLimiteDeGrupos.finita
#print axioms CodexBLimiteDeGrupos.comun_clase
#print axioms CodexBLimiteDeGrupos.ejemplo
