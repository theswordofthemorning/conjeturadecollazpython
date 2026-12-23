import CodexBCima

/- Codex B · Una función inyectiva y calculable por techos finitos.
   Cada flecha sale del pie de la cima hacia el nombre retirado en ella. -/
namespace CodexBRecorrido
open Salidas IgualdadIdentitaria CodexBFila CodexBPrimerExceso CodexBTechoFisico
open CodexBPermanencia CodexBFinito CodexBCima
variable {x y z b s u v i k : ℕ}

def L (x : ℕ) := if x%2=1 ∧ x%3≠2 then G (fila x) else x
def Vuelve (x : ℕ) := ∃ k, L^[k+1] x=x
def Tramo (b x y : ℕ) := ∃ k, L^[k] x=y ∧ ∀ i<k, cima (L^[i] x)≤b

theorem aplica (p : Admite x) : L x=G (fila x) := ite_eq_left p

theorem adm (p : Admite x) : Admite (L x) := by
  rw [aplica p]
  exact (bien (asociado (es_cima p.1).2.1)).1

theorem total : Function.Injective L := by
  intro x y e
  by_cases p : Admite x
  · have q := adm p
    rw [e] at q
    by_cases t : Admite y
    · rw [aplica p,aplica t] at e
      exact CodexBCima.inyectiva p t
        (CodexBFinito.inyectiva (es_cima p.1).2.1 (es_cima t.1).2.1 e)
    rw [show L y=y from ite_eq_right t] at q
    exact (t q).elim
  rw [show L x=x from ite_eq_right p] at e
  by_cases t : Admite y
  · exact (p (e.symm ▸ adm t)).elim
  rwa [show L y=y from ite_eq_right t] at e

theorem mismo (p : Admite x) : Identicos x (L x) := by
  rw [aplica p]
  exact identicos_trans (misma p) (identicos_symm (CodexBVuelta.misma_clase (es_cima p.1).2.1))

theorem pasos (p : Admite x) (i : ℕ) : Admite (L^[i] x) ∧ Identicos x (L^[i] x) := by
  induction i with
  | zero => exact ⟨p,identicos_refl x⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨adm ih.1,identicos_trans ih.2 (mismo ih.1)⟩

theorem retiro (p : Admite x) (e : cima x=b+1) : SaleDeLista b (L x) := by
  rw [aplica p]
  obtain ⟨_,h,q⟩ := es_cima p.1
  have m := (asociado h).2
  rwa [show 2*fila x-1=b by omega] at m

theorem previo (p : Admite x) : (∃ y, L y=x) ↔ ¬Permanece x := by
  rw [←cubre p]
  constructor
  · rintro ⟨y,e⟩
    by_cases t : Admite y
    · rw [aplica t] at e
      exact ⟨fila y,(CodexBFinito.aplica (es_cima t.1).2.1).mp e⟩
    rw [show L y=y from ite_eq_right t] at e
    exact (t (e.symm ▸ p)).elim
  rintro ⟨n,h⟩
  obtain ⟨y,⟨q,r⟩,_⟩ := sobre h.1
  exact ⟨y,by rw [aplica q,r];exact (CodexBFinito.aplica h.1).mpr h⟩

theorem tramo_cero (x b : ℕ) : Tramo b x x := ⟨0,rfl,fun i p=>by omega⟩

theorem concatena (a : Tramo b x y) (p : cima y=b+1) (c : Tramo b (L y) z) :
    Tramo (b+1) x z := by
  obtain ⟨i,f,g⟩ := a
  obtain ⟨j,h,k⟩ := c
  have r (d : ℕ) : L^[i+1+d] x=L^[d] (L y) := by
    rw [add_comm,Function.iterate_add_apply,Function.iterate_succ_apply',f]
  refine ⟨i+1+j,by rw [r,h],?_⟩
  intro d l
  rcases lt_trichotomy d i with m|m|m
  · exact (g _ m).trans (by omega)
  · rw [m,f,p]
  obtain ⟨v,w⟩ := Nat.exists_eq_add_of_le m
  rw [w,r]
  exact (k _ (by omega)).trans (by omega)

theorem alarga (a : Tramo b x y) (h : b≤s) : Tramo s x y := by
  obtain ⟨i,f,g⟩ := a
  exact ⟨i,f,fun j l=>(g _ l).trans h⟩

theorem mismo_techo (p : Admite x) (e : cima x=b+1) :
    Sale b x (b+1) ∧ x≤b :=
  ⟨por_primera (e ▸ (correcta x).1) rfl,by have := (es_cima p.1).1;omega⟩

theorem unidos (p : Admite x) (h : cima x≤b) : Sale b x s ↔ Sale b (L x) s := by
  obtain ⟨c,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (show cima x≠0 by have := (es_cima p.1).1;omega)
  have u := (mismo_techo p e).1
  obtain ⟨⟨t,d⟩,f⟩ := retiro p e
  have a : Sale b x s ↔ Sale b (c+1) s :=
    ⟨despues u (by omega),prolonga u (by omega)⟩
  by_cases m : t=c+1
  · subst t
    rw [a]
    exact ⟨prolonga d.2.2.1 (by omega),despues d.2.2.1 (by omega)⟩
  have j := (rival d f m).1
  have g := sigue d.2.2.1 (CodexBPrimerExceso.mayor j)
  rw [a]
  exact ⟨fun k=>prolonga g (by omega) (despues j (by omega) k),
    fun k=>prolonga j (by omega) (despues g (by omega) k)⟩

theorem unidos_tramo (p : Admite x) (a : Tramo b x y) : Sale b x s ↔ Sale b y s := by
  obtain ⟨i,rfl,h⟩ := a
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (ih (fun _ l=>h _ (by omega))).trans (unidos (pasos p i).1 (h i (by omega)))

end CodexBRecorrido

#print axioms CodexBRecorrido.total
#print axioms CodexBRecorrido.mismo
#print axioms CodexBRecorrido.retiro
#print axioms CodexBRecorrido.previo
#print axioms CodexBRecorrido.concatena
#print axioms CodexBRecorrido.unidos_tramo
