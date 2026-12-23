import CodexBRayo

/- Codex B · Los máximos sucesivos del mapa L son cimas reales del
   mismo origen. Se pierde la prolongación al cerrar su vuelta en L. -/
namespace CodexBMarcasAltura
open Salidas IgualdadIdentitaria CodexBFila CodexBPrimerExceso CodexBTechoFisico
open CodexBPermanencia CodexBCima CodexBRecorrido CodexBCadenas CodexBRayo
variable {x y z m b c i j s t : ℕ}

def Cierra (b x : ℕ) := x≤b ∧ Sale b x (b+1) ∧
    ∃ a, Lider b (b+1) a ∧ ¬Activo (b+1) a

theorem cota (p : Admite x) : L x<cima x := by
  have u := (bien (CodexBFinito.asociado (es_cima p.1).2.1)).2
  rw [aplica p,(es_cima p.1).2.2]
  omega

theorem anexa (a : Tramo b x y) (h : cima y≤b) : Tramo b x (L y) := by
  obtain ⟨i,e,w⟩ := a
  refine ⟨i+1,by rw [Function.iterate_succ_apply',e],?_⟩
  intro j l
  by_cases f : j=i
  · rwa [f,e]
  exact w _ (by omega)

theorem cota_inicial (p : Admite x) (l : x≤b) (s : Activo b x ∨
    ∃ k, L^[k+1] m=x ∧ Permanece m) : ∃ a, Activo b a ∧ Tramo b a x := by
  rcases s with u|⟨k,f,t⟩
  · exact ⟨x,u,tramo_cero _ _⟩
  have q := admisible (t m le_rfl)
  generalize k+1=d at f
  subst x
  clear p
  induction d with
  | zero => exact ⟨m,t b l,tramo_cero _ _⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply'] at l ⊢
    by_cases w : cima (L^[d] m)≤b
    · obtain ⟨a,u,h⟩ := ih ((es_cima (pasos q d).1.1).1.le.trans w)
      exact ⟨a,u,anexa h w⟩
    obtain ⟨c,e⟩ := Nat.exists_eq_succ_of_ne_zero
      (show cima (L^[d] m)≠0 by omega)
    exact ⟨_,activo (retiro (pasos q d).1 e).1 l (by omega),tramo_cero _ _⟩

theorem comienza (p : Admite x) (l : x≤b) (u : ¬Vuelve x) :
    ∃ a, Activo b a ∧ Tramo b a x := by
  obtain ⟨m,t,i,r⟩ := arranque p u
  apply cota_inicial (m:=m) p l
  cases i with
  | zero => exact Or.inl (r ▸ t b (by rwa [←r] at l))
  | succ i => exact Or.inr ⟨i,r,t⟩

theorem cierre (p : Admite x) (g : Cierra b x) : Vuelve x := by
  by_contra h
  obtain ⟨l,w,a,u,d⟩ := g
  obtain ⟨c,⟨s,t⟩,r⟩ := comienza p l h
  have e := unico t.2.2.1 ((unidos_tramo (admisible ⟨_,t⟩) r).mpr w)
  subst s
  have f := dos_lideres t u
  subst c
  obtain ⟨y,k,v,_,m,_⟩ := exacta u
  have py : Admite y := by obtain ⟨i,rfl,_⟩:=k;exact (pasos (admisible ⟨_,u⟩) i).1
  have q : (b+1)%2=0 := by have := altura (x:=a) ⟨⟨_,u⟩,d⟩;omega
  have z := final_par m v q
  have h' := unico_por_altura (retiro py z) (show SaleDeLista b a from ⟨⟨_,u⟩,d⟩)
  obtain ⟨i,e,_⟩ := r
  obtain ⟨j,f,_⟩ := k
  have loop : Vuelve a := ⟨j,by rw [Function.iterate_succ_apply',f,h']⟩
  exact h (e ▸ (viaja _ _).mpr loop)

theorem marca (p : Admite x) (a : Tramo b x y) (h : b<cima y) :
    ∃ s, Sale b x s ∧ cima s=cima y := by
  have d := por_primera (correcta y).1 (show cima y=cima y-1+1 by omega)
  obtain ⟨s,r⟩ := corta d (show b≤cima y-1 by omega)
  exact ⟨s,(unidos_tramo p a).mpr r,
    fin_unico (correcta s).1 (final_impar r (correcta y).1 h) (correcta s).2 (correcta y).2⟩

theorem excede (p : Admite x) (h : ¬Vuelve x) (b : ℕ) :
    ∃ k, b<cima (L^[k] x) := by
  by_contra! u
  have z := sin_retorno.mp h
  let A := Finset.range (b+1)
  have sub : (A.image (fun i=>L^[i] x)) ⊆ Finset.range b := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (((es_cima (pasos p i).1.1).1).trans_le (u i))
  have g := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ z] at g
  unfold A at g
  simp at g

theorem mismas_cimas (p : Admite x) (h : ¬Vuelve x) (b : ℕ) :
    ∃ s k, Sale b x s ∧ cima s=cima (L^[k] x) ∧
      b<cima (L^[k] x) ∧ ∀ j<k, cima (L^[j] x)≤b := by
  have e := excede p h b
  have t := Nat.find_spec e
  have f : ∀ j<Nat.find e, cima (L^[j] x)≤b :=
    fun _ l=>le_of_not_gt (Nat.find_min e l)
  obtain ⟨s,r,g⟩ := marca p ⟨_,rfl,f⟩ t
  exact ⟨s,_,r,g,t,f⟩

end CodexBMarcasAltura

#print axioms CodexBMarcasAltura.comienza
#print axioms CodexBMarcasAltura.cierre
#print axioms CodexBMarcasAltura.marca
#print axioms CodexBMarcasAltura.excede
#print axioms CodexBMarcasAltura.mismas_cimas
