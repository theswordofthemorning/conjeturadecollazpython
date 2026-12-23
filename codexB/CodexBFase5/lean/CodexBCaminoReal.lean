import CodexBTramosReales

/- Codex B · J se prolonga por cero. Un mínimo por clase,
   un camino simple desde él, las demás componentes son vueltas. -/
namespace CodexBCaminoReal
open Salidas CodexBComponente CodexBPrimerExceso CodexBComponenteAbierta
open CodexBCambiosCiclo CodexBEntrada CodexBFila CodexBCima CodexBRecorrido
open CodexBVuelta CodexBListaCompleta CodexBSaldoCompleto IgualdadIdentitaria
open CodexBUnionReal CodexBTramosReales CodexBRayo CodexBImagenReal
variable {b c m n i j x y s : ℕ}

def VuelveJ (x : ℕ) := ∃ i, J^[i+1] x=x
def Fin (x : ℕ) := ∃ i, J^[i] x=0

theorem origen (h : 0<J x) : Admite x := by
  unfold Admite
  by_contra f
  rw [J,ite_eq_right f] at h
  omega

theorem cancela (p : 0<J x) (g : J x=J y) : x=y :=
  CodexBUnionReal.inyectiva (origen p) (origen (g ▸ p)) p g

theorem falta (r : Raices.Minimo m) (g : J x=m) : False :=
  (imagen (cumple r)).mp ⟨x,origen (g.symm ▸ r.1),g⟩ r

theorem traza (p : 0<J^[i] x) : 0<x ∧ Identicos x (J^[i] x) := by
  induction i with
  | zero => exact ⟨p,identicos_refl _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at p ⊢
    have q := origen p
    obtain ⟨u,e⟩ := ih (by have := q.1;omega)
    exact ⟨u,identicos_trans e (CodexBUnionReal.mismo q p).2.clase⟩

theorem vuelveJ (p : Admite x) (h : ¬Fin x) (r : Repite x) : VuelveJ x := by
  have g (k : ℕ) : J^[k] x=L^[k] x := by
    induction k with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      by_contra f
      have q := (pasos p i).1
      obtain ⟨b,t⟩ := Nat.exists_eq_succ_of_ne_zero
        (show cima (L^[i] x)≠0 by have := (es_cima q.1).1;omega)
      have w := (cambia q t).mp f
      have u : Fin (J (L^[i] x)) := by
        rcases retrocede w q t with e|⟨_,_,_,z⟩
        · exact ⟨0,e⟩
        exact termina z
      obtain ⟨j,b⟩ := u
      exact h ⟨j+(i+1),by rw [Function.iterate_add_apply,Function.iterate_succ_apply',ih,b]⟩
  obtain ⟨a,q,e,_⟩ := Raices.existe (show 0<x by have := p.1;omega)
  have v : Vuelve x := by
    by_contra f
    exact ((en_clase q p (identicos_symm e)).mp f).1 ((CodexBEntrada.clase e).mp r)
  obtain ⟨i,e⟩ := v
  exact ⟨i,(g _).trans e⟩

theorem fugaJ (p : Admite x) (h : ¬Repite x) (i : ℕ) :
    J^[i] x=L^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact en_fuga (pasos p _).1 (fun r=>h ((CodexBEntrada.clase (pasos p _).2).mpr r))

theorem acaba (a : Raices.Minimo m) : Fin m ↔ Repite m := by
  constructor
  · rintro ⟨i,e⟩
    by_contra r
    rw [fugaJ (cumple a) r] at e
    have u := (pasos (cumple a) i).1.1
    omega
  intro r
  obtain ⟨_,q⟩ := CodexBFronteraCiclo.ultimo a r
  exact termina q

theorem corta (u : Admite x) (p : 0<x) (f : Fin x) :
    ∃ i, 0<J^[i] x ∧ Vuelta (fila (J^[i] x)) ∧ Identicos x (fila (J^[i] x)) := by
  have h : ∃ d, J^[d] x=0 := f
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find h≠0 from fun g=>by have u:=Nat.find_spec h;rw [g] at u;exact p.ne' u)
  have q : 0<J^[i] x := Nat.pos_of_ne_zero (Nat.find_min h (by omega))
  have w := Nat.find_spec h
  rw [e,Function.iterate_succ_apply'] at w
  have t : Admite (J^[i] x) := by
    cases i with
    | zero =>
      exact u
    | succ i =>
      rw [Function.iterate_succ_apply'] at q ⊢
      exact (CodexBUnionReal.mismo (origen q) q).1
  exact ⟨i,q,(terminal t).mp w,identicos_trans (traza q).2 (misma t)⟩

end CodexBCaminoReal


namespace CodexBCaminoReal
open Salidas CodexBEntrada CodexBFila CodexBCima CodexBRecorrido
open CodexBVuelta IgualdadIdentitaria CodexBUnionReal CodexBRayo
variable {m i j x y : ℕ}

theorem alcance (r : Raices.Minimo m) (q : 0<J^[i] m)
    (e : J^[i] m=J^[j] x) : ∃ k, J^[k] m=x ∧ i=k+j := by
  induction j generalizing i with
  | zero => exact ⟨_,e,rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at e
    cases i with
    | zero => exact (falta r e.symm).elim
    | succ i =>
      rw [Function.iterate_succ_apply'] at q e
      have u := (origen q).1
      obtain ⟨k,t,h⟩ := ih (by omega : 0<J^[i] m) (cancela q e)
      exact ⟨k,t,by omega⟩

theorem simple (r : Raices.Minimo m) (q : 0<J^[i] m)
    (e : J^[i] m=J^[j] m) : i=j := by
  obtain ⟨k,f,t⟩ := alcance r q e
  cases k with
  | zero => omega
  | succ k =>
    rw [Function.iterate_succ_apply'] at f
    exact (falta r f).elim

theorem desde_minimo (a : Raices.Minimo m) (p : Admite x) (e : Identicos m x)
    (h : Fin x) : ∃ i, J^[i] m=x := by
  have u : 0<x := by have := p.1;omega
  obtain ⟨j,q,v,t⟩ := corta p u h
  have r := (CodexBEntrada.clase (identicos_trans (identicos_trans e t) (repite v).2)).mpr
    (show Repite (2*fila (J^[j] x)) from ⟨0,(repite v).1⟩)
  obtain ⟨i,f,w,g⟩ := corta (cumple a) a.1 ((acaba a).mpr r)
  have d := unico_en_clase w v (identicos_trans (identicos_symm g) (identicos_trans e t))
  have ad {z i : ℕ} (l : Admite z) (l' : 0<J^[i] z) : Admite (J^[i] z) := by
    cases i with
    | zero => exact l
    | succ i =>
      rw [Function.iterate_succ_apply'] at l' ⊢
      exact (CodexBUnionReal.mismo (origen l') l').1
  have c := CodexBCima.inyectiva (ad (cumple a) f) (ad p q) d
  obtain ⟨k,b,_⟩ := alcance a f c
  exact ⟨k,b⟩

theorem camino (a : Raices.Minimo m) (p : Admite x) (e : Identicos m x) :
    ¬VuelveJ x ↔ ∃! i, J^[i] m=x := by
  have v : 0<x := by have := p.1;omega
  constructor
  · intro h
    by_cases q : Repite x
    · obtain ⟨i,f⟩ := desde_minimo a p e (of_not_not (fun g=>h (vuelveJ p g q)))
      exact ⟨i,f,fun j g=>simple a (g.symm ▸ v) (g.trans f.symm)⟩
    have t : ¬Vuelve x := by
      rintro ⟨i,g⟩
      exact h ⟨i,(fugaJ p q _).trans g⟩
    obtain ⟨r,i,f,l⟩ := (en_clase a p e).mp t
    exact ⟨i,(fugaJ (cumple a) r _).trans f,fun j g=>l _ ((fugaJ (cumple a) r _).symm.trans g)⟩
  rintro ⟨i,f,_⟩ ⟨j,t⟩
  have g : J^[j+1+i] m=J^[i] m := by rw [Function.iterate_add_apply,f,t]
  have := simple a (show 0<J^[i] m by omega) g.symm
  omega

end CodexBCaminoReal

#print axioms CodexBCaminoReal.acaba
#print axioms CodexBCaminoReal.simple
#print axioms CodexBCaminoReal.camino

