import CodexBCadenas

/- Codex B · Una clase sin repetición deja un solo camino infinito.
   Todas las demás órbitas del mapa L son vueltas finitas, aun allí. -/
namespace CodexBRayo
open Salidas IgualdadIdentitaria CodexBFila CodexBPrimerExceso CodexBPermanencia
open CodexBEntrada CodexBCima CodexBRecorrido CodexBCadenas
variable {x y z b i m k n : ℕ}

theorem viaja (x d : ℕ) : Vuelve (L^[d] x) ↔ Vuelve x := by
  unfold Vuelve
  refine exists_congr (fun k=>?_ )
  rw [←Function.iterate_add_apply,add_comm,Function.iterate_add_apply]
  exact (total.iterate d).eq_iff

theorem sin_retorno : ¬Vuelve x ↔ Function.Injective (fun i=>L^[i] x) := by
  constructor
  · intro h u v f
    change L^[u] x=L^[v] x at f
    rcases lt_trichotomy u v with g|g|g
    · obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero (show v-u≠0 by omega)
      exact (h ⟨d,by rw [← Nat.succ_eq_add_one,←e];exact Function.iterate_cancel total f.symm⟩).elim
    · exact g
    obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero (show u-v≠0 by omega)
    exact (h ⟨d,by rw [← Nat.succ_eq_add_one,←e];exact Function.iterate_cancel total f⟩).elim
  rintro h ⟨k,e⟩
  have u : k+1=0 := h e
  omega

theorem primero (p : Permanece x) : ¬Vuelve x := by
  rintro ⟨k,e⟩
  rw [Function.iterate_succ_apply'] at e
  exact ((previo (admisible (p x le_rfl))).mp ⟨_,e⟩) p

theorem arranque (p : Admite x) (h : ¬Vuelve x) :
    ∃ m, Permanece m ∧ ∃ i, L^[i] m=x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases f : Permanece x
    · exact ⟨x,f,0,rfl⟩
    obtain ⟨y,g⟩ := (previo p).mpr f
    have py : Admite y := by
      by_contra k
      rw [show L y=y from ite_eq_right k] at g
      exact k (g.symm ▸ p)
    obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero
      (show cima y≠0 by have := (es_cima py.1).1;omega)
    rcases dos_casos py e with ⟨_,d,a,_⟩|⟨z,t,l,d,a,_⟩
    · subst x
      exact (h ⟨d,by rw [Function.iterate_succ_apply',a]⟩).elim
    have j : L^[d+1] z=x := by rw [Function.iterate_succ_apply',a,g]
    have u : ¬Vuelve z := fun q=>h (j ▸ (viaja _ _).mpr q)
    obtain ⟨m,w,i,r⟩ := ih z (g ▸ l) (admisible ⟨_,t⟩) u
    exact ⟨m,w,d+1+i,by rw [Function.iterate_add_apply,r,j]⟩

theorem rayo (p : Admite x) :
    ¬Vuelve x ↔ ∃! m, Permanece m ∧ ∃ i, L^[i] m=x := by
  constructor
  · intro h
    obtain ⟨m,j,i,a⟩ := arranque p h
    refine ⟨m,⟨j,i,a⟩,?_⟩
    rintro z ⟨q,d,e⟩
    have u := (pasos (admisible (q z le_rfl)) d).2
    have v := (pasos (admisible (j m le_rfl)) i).2
    rw [a] at v
    rw [e] at u
    exact CodexBCorrespondencia.una (CodexBPermanencia.minimo q)
      (CodexBPermanencia.minimo j) (identicos_trans u (identicos_symm v))
  rintro ⟨m,⟨f,i,rfl⟩,_⟩ g
  exact primero f ((viaja _ _).mp g)

theorem en_clase (a : Raices.Minimo m) (p : Admite x) (e : Identicos m x) :
    ¬Vuelve x ↔ ¬Repite m ∧ ∃! i, L^[i] m=x := by
  constructor
  · intro h
    obtain ⟨z,q,i,r⟩ := arranque p h
    have u := (pasos (admisible (q z le_rfl)) i).2
    rw [r] at u
    have f := CodexBCorrespondencia.una (CodexBPermanencia.minimo q) a
      (identicos_trans u (identicos_symm e))
    subst z
    exact ⟨fuga.mpr (escapa q),i,r,fun d l=>sin_retorno.mp (primero q) (l.trans r.symm)⟩
  rintro ⟨h,i,rfl,_⟩ g
  exact primero (persiste a (fuga.mp h)) ((viaja _ _).mp g)

theorem al_minimo (a : Raices.Minimo m) : Vuelve m ↔ Repite m := by
  have h := en_clase a (cumple a) (identicos_refl _)
  constructor
  · intro f
    by_contra g
    exact primero (persiste a (fuga.mp g)) f
  intro f
  exact of_not_not (fun q=>(h.mp q).1 f)

theorem todas : (∀ x, Admite x → Vuelve x) ↔ ∀ x, 0<x → Repite x := by
  constructor
  · intro h x p
    obtain ⟨m,a,e,_⟩ := Raices.existe p
    exact (clase e).mpr ((al_minimo a).mp (h _ (cumple a)))
  intro h x p
  obtain ⟨m,a,e,_⟩ := Raices.existe (show 0<x by have := p.1;omega)
  exact of_not_not (fun q=>((en_clase a p (identicos_symm e)).mp q).1 (h _ a.1))

theorem criterio : Collatz ↔
    (∀ x, Admite x → Vuelve x) ∧ (∀ n, CodexBVuelta.Vuelta n → n=1) := by
  rw [CodexBCorrespondencia.criterio,CodexBCorrespondencia.sobreyectiva,
      CodexBCorrespondencia.solo_uno,todas,CodexBVuelta.ciclos]

end CodexBRayo

#print axioms CodexBRayo.sin_retorno
#print axioms CodexBRayo.arranque
#print axioms CodexBRayo.rayo
#print axioms CodexBRayo.en_clase
#print axioms CodexBRayo.al_minimo
#print axioms CodexBRayo.todas
#print axioms CodexBRayo.criterio
