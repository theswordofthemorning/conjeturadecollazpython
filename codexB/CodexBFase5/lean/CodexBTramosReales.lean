import CodexBFronteraCiclo

/- Codex B · Hasta su última flecha, cada vuelta que se abre
   en el registro completo conserva exactamente su orden. -/
namespace CodexBTramosReales
open Salidas CodexBComponente CodexBPrimerExceso CodexBComponenteAbierta
open CodexBCambiosCiclo CodexBEntrada CodexBFila CodexBCima CodexBRecorrido
open CodexBVuelta CodexBListaCompleta CodexBSaldoCompleto IgualdadIdentitaria
open CodexBUnionReal CodexBCadenas CodexBFronteraCiclo
variable {b c m n i x y s : ℕ}

theorem con_salida (p : Admite x) (l : CodexBCima.cima x≤b) (g : Sale b x s) :
    J x=L x := by
  by_contra h
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (show CodexBCima.cima x≠0 by have := (es_cima p.1).1;omega)
  obtain ⟨_,r⟩ := corta ((unidos p l).mp g) (show d+1≤b by omega)
  exact no_sale (cabe ((cambia p e).mp h)) r

theorem igual (p : Admite x) (g : Sale b x s)
    (h : ∀ j< i, CodexBCima.cima (L^[j] x)≤b) : J^[i] x=L^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have t : Tramo b x (L^[i] x) := ⟨i,rfl,fun j l=>h _ (by omega)⟩
    rw [Function.iterate_succ_apply',ih (fun j l=>h j (by omega)),Function.iterate_succ_apply']
    exact con_salida (pasos p i).1 (h i (by omega)) ((unidos_tramo p t).mp g)

theorem pie (r : Cambio b x) :
    ∃ y, Admite y ∧ CodexBCima.cima y=b+1 ∧ L y=x ∧ Tramo b x y := by
  have a := CodexBTechoFisico.altura r.1
  have f : Fila ((b+1)/2) := by unfold Fila;omega
  obtain ⟨y,⟨p,k⟩,_⟩ := CodexBCima.sobre f
  have e : CodexBCima.cima y=b+1 := by have := (es_cima p.1).2.2;omega
  exact ⟨y,p,e,CodexBTechoFisico.unico_por_altura (retiro p e) r.1,
    lider_hasta (CodexBFronteraCiclo.cima r) p e⟩

theorem anterior (r : Primero b x) : ∃ c<b, Cambio c x := by
  induction b with
  | zero =>
    have q : x≤0 := r.2.1 0
    have := r.1
    omega
  | succ b ih =>
    by_cases e : ∃ j,iterar j x=b+1
    · exact ⟨b,by omega,frontera.mpr ⟨r,r.2.1,e⟩⟩
    push Not at e
    obtain ⟨c,u,g⟩ := ih ⟨r.1,fun j=>by have := r.2.1 j;have := e j;omega,
      fun _ u f a=>r.2.2 _ u f (fun j=>(a j).trans (by omega))⟩
    exact ⟨c,by omega,g⟩

theorem retrocede (r : Cambio b x) (p : Admite y) (e : CodexBCima.cima y=b+1) :
    J y=0 ∨ (x<J y ∧ ∃ c<b, Cambio c (J y)) := by
  obtain ⟨n,v,l,_,w⟩ := cambio_ciclo r
  rcases l.eq_or_lt with h|h
  · left
    exact (CodexBImagenReal.terminal p).mpr (by rw [show fila y=n by unfold fila;omega];exact v)
  have f : 2*n≤b := by omega
  obtain ⟨a,d⟩ := relevo r v w f
  rw [formula p e,d]
  exact .inr ⟨a,anterior (base v f)⟩

theorem desarma (r : Cambio b x) :
    ∃ k, L^[k+1] x=x ∧ (∀ i≤k, J^[i] x=L^[i] x ∧ x≤L^[i] x) ∧
      CodexBCima.cima (L^[k] x)=b+1 ∧
      (J^[k+1] x=0 ∨ (x<J^[k+1] x ∧ ∃ c<b, Cambio c (J^[k+1] x))) := by
  obtain ⟨y,p,e,h,k,rfl,g⟩ := pie r
  have q := CodexBFronteraCiclo.cima r
  have u := admisible ⟨_,q⟩
  have t (i : ℕ) (l : i≤k) : J^[i] x=L^[i] x ∧ x≤L^[i] x := by
    have w := fun j (a : j< i)=>g j (by omega)
    exact ⟨igual u q.2.2.1 w,menor_cadena q ⟨_,rfl,w⟩⟩
  refine ⟨k,by rw [Function.iterate_succ_apply',h],t,e,?_⟩
  rw [Function.iterate_succ_apply',(t _ le_rfl).1]
  exact retrocede r p e

theorem termina (r : Cambio b x) : ∃ i, J^[i] x=0 := by
  induction b using Nat.strong_induction_on generalizing x with
  | h b ih =>
    obtain ⟨k,_,_,_,f|⟨_,c,l,w⟩⟩ := desarma r
    · exact ⟨_,f⟩
    obtain ⟨i,g⟩ := ih c l w
    exact ⟨i+(k+1),by rw [Function.iterate_add_apply,g]⟩

end CodexBTramosReales

#print axioms CodexBTramosReales.igual
#print axioms CodexBTramosReales.desarma
#print axioms CodexBTramosReales.termina

