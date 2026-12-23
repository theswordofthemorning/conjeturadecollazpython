import CodexBEmpate

/- Codex B · La imagen de la fila 3k+1 y las dos obstrucciones.
   El máximo lleva una sola vez cada origen no mínimo y cada mínimo cíclico. -/
namespace CodexBCorrespondencia
open Salidas IgualdadIdentitaria CodexBIdentidad CodexBVisita CodexBFila
open CodexBEntrada CodexBEmpate
variable {x y n b d : ℕ}

theorem min_iff (hx : 0<x) :
    Raices.Minimo x ↔ ¬∃ d, Primera x d := by
  constructor
  · rintro g ⟨d,⟨z,u,t,i,e⟩,_⟩
    exact (g.2 z u (QuinceMenos.encuentro e.symm)).not_gt t
  intro h
  refine ⟨hx,fun y hy a=>?_⟩
  by_contra! u
  obtain ⟨i,j,e⟩ := (shortcut _ _).mp a
  have b : ∃ k, UnSigno.visita x (iterar k x) := ⟨i,y,hy,u,j,e.symm⟩
  classical
  exact h ⟨Nat.find b,Nat.find_spec b,fun _ h=>Nat.find_min b h⟩

theorem clave_fila (p : Admite x) (h : Primera x d) : Fila (clave (iterar d x)) := by
  unfold Fila clave
  unfold Admite at p
  cases d with
  | zero =>
    have t := (fecha_cero (by omega)).mp h
    have w := @tres x
    change (if x%3=1 then x else 2*x)%3=1
    split <;> omega
  | succ d =>
    have := trito p.1 d
    split <;> omega

theorem sin_empate_iff (p : Admite x) :
    (∃ n, Fila n ∧ ¬Empate n ∧ mayor n=x) ↔ ¬Raices.Minimo x := by
  have t := p.1
  rw [min_iff (by omega),not_not]
  constructor
  · rintro ⟨n,h,b,k⟩
    obtain ⟨_,d,a,_⟩ := (baja h).mp ⟨b,k.symm⟩
    exact ⟨d,a⟩
  · rintro ⟨d,e⟩
    have h := clave_fila p e
    obtain ⟨b,g⟩ := (baja h).mpr ⟨p,d,e,rfl⟩
    exact ⟨_,h,b,g.symm⟩

theorem no_min (a : Fila n) (b : ¬Empate n) : ¬Raices.Minimo (mayor n) :=
  (sin_empate_iff (cotas a).1).mp ⟨n,a,b,rfl⟩

theorem inyectiva (a : Fila n) (k : Fila b) (e : mayor n=mayor b) : n=b := by
  by_cases f : Empate n <;> by_cases j : Empate b
  · exact unico a k f j e
  · exact False.elim (no_min k j (e ▸ (del_empate a f).1))
  · exact False.elim (no_min a f (e.symm ▸ (del_empate k j).1))
  exact sin_empate a k f j e

theorem imagen (p : Admite x) :
    (∃ n, Fila n ∧ mayor n=x) ↔ ¬Raices.Minimo x ∨ Repite x := by
  constructor
  · rintro ⟨n,h,rfl⟩
    by_cases e : Empate n
    · exact Or.inr ((aparece (del_empate h e).1).mp ⟨n,h,e,rfl⟩)
    exact Or.inl (no_min h e)
  intro h
  by_cases a : Raices.Minimo x
  · obtain ⟨n,k,_,g⟩ := (aparece a).mpr (h.resolve_left (not_not.mpr a))
    exact ⟨n,k,g⟩
  obtain ⟨n,k,_,g⟩ := (sin_empate_iff p).mpr a
  exact ⟨n,k,g⟩

theorem ausente (p : Admite x) :
    (¬∃ n, Fila n ∧ mayor n=x) ↔
    Raices.Minimo x ∧ Function.Injective (fun i => iterar i x) := by
  rw [imagen p,not_or,not_not,fuga]

theorem sobreyectiva :
    (∀ x, Admite x → ∃ n, Fila n ∧ mayor n=x) ↔ ∀ y, 0<y → Repite y := by
  constructor
  · intro h y hy
    obtain ⟨m,p,e,_⟩ := Raices.existe hy
    exact (clase e).mpr (((imagen (cumple p)).mp (h m (cumple p))).resolve_left (not_not.mpr p))
  intro h x p
  exact (imagen p).mpr (Or.inr (h x (by have := p.1;omega)))

theorem una (p : Raices.Minimo x) (q : Raices.Minimo y) (e : Identicos x y) : x=y :=
  le_antisymm (p.2 _ q.1 e) (q.2 _ p.1 (identicos_symm e))

theorem unidad : Raices.Minimo 1 := ⟨by decide,fun _ h _=>h⟩

theorem primero : Empate 1 ∧ mayor 1=1 := by
  have a : Entra 1 1 := ⟨⟨1,rfl⟩,0,rfl,by intros;omega⟩
  exact (entra_minimo unidad a).2

theorem solo_uno :
    (∀ n, Fila n → Empate n → n=1) ↔ ∀ y, 0<y → Repite y → Identicos y 1 := by
  constructor
  · intro h y hy r
    obtain ⟨m,p,e,_⟩ := Raices.existe hy
    obtain ⟨n,k,q,t⟩ := (aparece p).mpr ((clase e).mp r)
    rw [h n k q,primero.2] at t
    rwa [←t] at e
  · intro h n k q
    have m := (del_empate k q).1
    have c := (aparece m).mp ⟨n,k,q,rfl⟩
    exact inyectiva k (by rfl : Fila 1) ((una m unidad (h _ m.1 c)).trans primero.2.symm)

theorem criterio : Collatz ↔
    (∀ x, Admite x → ∃ n, Fila n ∧ mayor n=x) ∧
    (∀ n, Fila n → Empate n → n=1) := by
  rw [sobreyectiva,solo_uno]
  constructor
  · intro h
    have a (y : ℕ) (p : 0<y) := (llega_a_1_iff y).mp (h y p)
    exact ⟨fun y hy => (clase (a y hy)).mpr ⟨0,1,rfl⟩,fun y hy _ => a y hy⟩
  rintro ⟨f,b⟩ x hx
  exact (llega_a_1_iff x).mpr (b x hx (f x hx))

theorem mismo_origen (a : Raices.Minimo x) (h : 1<x) :
    589824≤x ∧ x%589824 ∈ QuinceMenos.pendientes ∧
    ((∃ n, Fila n ∧ Empate n ∧ mayor n=x ∧ n≠1) ∨
     (¬∃ n, Fila n ∧ mayor n=x)) := by
  obtain ⟨p,q⟩ := Raices.obligado a h
  refine ⟨p,q,?_⟩
  by_cases r : Repite x
  · obtain ⟨n,k,e,g⟩ := (aparece a).mpr r
    refine Or.inl ⟨n,k,e,g,?_⟩
    rintro rfl
    rw [primero.2] at g
    omega
  exact Or.inr ((ausente (cumple a)).mpr ⟨a,fuga.mp r⟩)

end CodexBCorrespondencia

#print axioms CodexBCorrespondencia.sin_empate_iff
#print axioms CodexBCorrespondencia.inyectiva
#print axioms CodexBCorrespondencia.ausente
#print axioms CodexBCorrespondencia.sobreyectiva
#print axioms CodexBCorrespondencia.solo_uno
#print axioms CodexBCorrespondencia.criterio
#print axioms CodexBCorrespondencia.mismo_origen
