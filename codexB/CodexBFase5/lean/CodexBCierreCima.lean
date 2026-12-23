import CodexBVueltasLargas

/- Codex B · Certificado finito de una vuelta en L. Su menor altura
   es la mayor de las primeras cimas de los nombres de la vuelta. -/
namespace CodexBCierreCima
open Salidas CodexBFila CodexBPrimerExceso CodexBTechoFisico
open CodexBCima CodexBRecorrido CodexBCadenas CodexBRayo CodexBMarcasAltura
variable {x y b d z v i j k : ℕ}

theorem queda (g : Cierra b x) (p : Admite y) (r : Sale b y (b+1)) :
    L y≤b ∧ Sale b (L y) (b+1) := by
  by_cases h : cima y≤b
  · exact ⟨(cota p).le.trans h,(unidos p h).mp r⟩
  obtain ⟨_,_,a,t,u⟩ := g
  have k : SaleDeLista b a := ⟨⟨_,t⟩,u⟩
  have e := final_par r (by omega : b<cima y) (by have := altura k;omega)
  rw [unico_por_altura (retiro p e) k]
  exact ⟨t.2.1,t.2.2.1⟩

theorem dentro (g : Cierra b x) (p : Admite x) (i : ℕ) :
    L^[i] x≤b ∧ Sale b (L^[i] x) (b+1) ∧ cima (L^[i] x)≤b+1 := by
  have f (j : ℕ) : L^[j] x≤b ∧ Sale b (L^[j] x) (b+1) := by
    induction j with
    | zero => exact ⟨g.1,g.2.1⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact queda g (pasos p _).1 ih.2
  obtain ⟨a,u⟩ := f i
  refine ⟨a,u,?_⟩
  by_contra! h
  obtain ⟨_,_,q,r,t⟩ := g
  have w := altura (x:=q) ⟨⟨_,r⟩,t⟩
  exact h.ne' (final_par u (by omega) (by omega))

theorem mayor_cima (h : Vuelve x) :
    ∃ i, ∀ j, cima (L^[j] x)≤cima (L^[i] x) := by
  obtain ⟨d,g⟩ := h
  obtain ⟨i,_,t⟩ := Finset.exists_max_image (Finset.range (d+1))
    (fun k=>cima (L^[k] x)) ⟨0,by simp⟩
  refine ⟨i,?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases a : j<d+1
    · exact t _ (Finset.mem_range.mpr a)
    obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le (le_of_not_gt a)
    rw [r,add_comm,Function.iterate_add_apply,g]
    exact ih k (by omega)

theorem primera (p : Admite x) (q : Admite y) (h : ∃ i, L^[i] x=y)
    (e : cima y=b+1) (m : ∀ j, cima (L^[j] x)≤b+1) : Tramo b x y := by
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  intro j l
  have w := m j
  by_contra! f
  have d : fila (L^[j] x)=fila y := by unfold fila;omega
  exact Nat.find_min h l (CodexBCima.inyectiva (pasos p _).1 q d)

theorem al_cerrar (p : Admite x) (r : Vuelve x) :
    ∃ b, Cierra b x ∧ ∃ i, cima (L^[i] x)=b+1 := by
  obtain ⟨i,h⟩ := mayor_cima r
  let y := L^[i] x
  have q : Admite y := (pasos p _).1
  obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (show cima y≠0 by have := (es_cima q.1).1;omega)
  change ∀ j, cima (L^[j] x)≤cima y at h
  rw [e] at h
  have u := primera p q ⟨i,rfl⟩ e h
  obtain ⟨d,f⟩ := (viaja _ i).mpr r
  rw [Function.iterate_succ_apply] at f
  have w : Tramo b (L y) y := by
    apply primera (adm q) q ⟨d,f⟩ e
    intro j
    unfold y
    rw [←Function.iterate_succ_apply,←Function.iterate_add_apply]
    exact h _
  have t := (mismo_techo q e).1
  obtain ⟨⟨s,m⟩,l⟩ := retiro q e
  have g := unico m.2.2.1 ((unidos_tramo (adm q) w).mpr t)
  subst s
  have a : cima x≤b+1 := h 0
  exact ⟨b,⟨by have := (es_cima p.1).1;omega,(unidos_tramo p u).mpr t,L y,m,l⟩,i,e⟩

theorem altura_exacta (p : Admite x) :
    (∃ b, b≤d ∧ Cierra b x) ↔
    Vuelve x ∧ ∀ i, cima (L^[i] x)≤d+1 := by
  constructor
  · rintro ⟨b,l,g⟩
    exact ⟨cierre p g,fun i=>(dentro g p i).2.2.trans (by omega)⟩
  rintro ⟨r,t⟩
  obtain ⟨b,g,i,e⟩ := al_cerrar p r
  exact ⟨b,by have := t i;omega,g⟩

theorem se_cierra (p : Admite x) : Vuelve x ↔ ∃ b, Cierra b x := by
  constructor
  · intro h
    obtain ⟨b,u,_⟩ := al_cerrar p h
    exact ⟨b,u⟩
  rintro ⟨b,u⟩
  exact cierre p u

end CodexBCierreCima

#print axioms CodexBCierreCima.dentro
#print axioms CodexBCierreCima.al_cerrar
#print axioms CodexBCierreCima.altura_exacta
#print axioms CodexBCierreCima.se_cierra
