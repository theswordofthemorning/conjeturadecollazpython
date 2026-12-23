import CodexBPredecesores

/- Codex B · La regla de los centros es inyectiva y cada clase sin
   repetición tiene un solo recorrido infinito. Empieza en el primero
   por precio, que no se identifica con el mínimo físico. -/
namespace CodexBRayoPrecio
open Filter CodexBEntorno CodexBEntrada CodexBFila CodexBLimiteL
open CodexBPredecesores CodexBPermanentePrecio CodexBInversaLocal
open IgualdadIdentitaria
variable {x y m : ℕ}

theorem por_orbita (x i : ℕ) : Regresa (limite^[i] x) ↔ Regresa x := by
  unfold Regresa
  refine exists_congr (fun k=>?_ )
  rw [←Function.iterate_add_apply,add_comm,Function.iterate_add_apply]
  exact (inyectiva.iterate i).eq_iff

theorem sin_retorno : ¬Regresa x ↔ Function.Injective (fun i=>limite^[i] x) := by
  constructor
  · intro h i j f
    change limite^[i] x=limite^[j] x at f
    rcases lt_trichotomy i j with g|g|g
    · obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero (show j-i≠0 by omega)
      exact (h ⟨d,by rw [←Nat.succ_eq_add_one,←e];exact Function.iterate_cancel inyectiva f.symm⟩).elim
    · exact g
    obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero (show i-j≠0 by omega)
    exact (h ⟨d,by rw [←Nat.succ_eq_add_one,←e];exact Function.iterate_cancel inyectiva f⟩).elim
  rintro h ⟨k,e⟩
  have u : k+1=0 := h e
  omega

theorem primero (p : Permanente m) : ¬Regresa m := by
  rintro ⟨k,e⟩
  rw [Function.iterate_succ_apply'] at e
  exact ((imagen (admite p)).mp ⟨_,(conserva (admite p) k).1,e⟩) p

theorem arranque (p : Admite x) (n : ¬Regresa x) :
    ∃ m, Permanente m ∧ ∃ i, limite^[i] m=x := by
  induction x using WellFounded.induction (measure rango).wf with
  | h x ih =>
    by_cases g : Permanente x
    · exact ⟨x,g,0,rfl⟩
    obtain ⟨z,t,a,i,e⟩ := previo_menor p n g
    have h := baja a (by have := p.1;omega) (fun w=>n (si_ciclo p w))
    have b : ¬Regresa z := fun v=>n (e ▸ (por_orbita _ _).mpr v)
    obtain ⟨m,q,k,w⟩ := ih z h t b
    exact ⟨m,q,i+k,by rw [Function.iterate_add_apply,w,e]⟩

theorem rayo (p : Admite x) :
    ¬Regresa x ↔ ∃! m, Permanente m ∧ ∃ i, limite^[i] m=x := by
  constructor
  · intro n
    obtain ⟨m,g,a⟩ := arranque p n
    refine ⟨m,⟨g,a⟩,?_⟩
    rintro z ⟨s,i,t⟩
    obtain ⟨k,f⟩ := a
    have u := (conserva (admite s) i).2
    have v := (conserva (admite g) k).2
    rw [t] at u
    rw [f] at v
    exact CodexBCentroFuga.unico s g (identicos_trans u (identicos_symm v))
  rintro ⟨m,⟨f,i,rfl⟩,_⟩ g
  exact primero f ((por_orbita _ _).mp g)

theorem en_clase (p : Admite x) (g : Permanente m) (h : Identicos m x) :
    ¬Regresa x ↔ ∃! i, limite^[i] m=x := by
  constructor
  · intro n
    obtain ⟨z,s,i,t⟩ := arranque p n
    have u := (conserva (admite s) i).2
    rw [t] at u
    have v := CodexBCentroFuga.unico s g (identicos_trans u (identicos_symm h))
    subst z
    exact ⟨i,t,fun k f=>sin_retorno.mp (primero g) (f.trans t.symm)⟩
  rintro ⟨i,rfl,_⟩ n
  exact primero g ((por_orbita _ _).mp n)

theorem todas : (∀ x, Admite x → Regresa x) ↔ ∀ x, 0<x → Repite x := by
  refine ⟨?_,fun h x p=>si_ciclo p (h _ (by have := p.1;omega))⟩
  intro h x p
  by_contra n
  obtain ⟨m,_,g⟩ := CodexBCentroFuga.minimo p n
  exact primero g (h _ (admite g))

end CodexBRayoPrecio

#print axioms CodexBRayoPrecio.arranque
#print axioms CodexBRayoPrecio.rayo
#print axioms CodexBRayoPrecio.en_clase
#print axioms CodexBRayoPrecio.todas
