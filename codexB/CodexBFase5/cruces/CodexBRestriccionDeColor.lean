import CodexBTestigosDeDieciocho

/- Codex B · El filtro comprueba todos los padres a la vez.
   Una visita detectada en la frontera se identifica mediante la
   inyectividad de la posición de los viajeros en la fecha 16. -/
namespace CodexBRestriccionDeColor
open Salidas (T iterar sumar)
open CodexBTestigosDeDieciocho
open CodexBSemillaLigera (tabla tabla_ok)
open CodexBEncuentroDieciseis (viajero unica)
open CodexBFechaDelRelevo (ausente)
open CodexBFiltroDeOrigenes (posible necesaria)
open CodexBRedDePlazo (evita sin)
attribute [local irreducible] T iterar tabla QuinceMenos.pendientes posible fila
variable {w z i j d k : ℕ} {xs : List ℕ}

theorem origen (h : es w=true) : viajero w := by
  rw [es,tabla_ok] at h
  exact CodexBMapaDeBits.lee_lista h

theorem ultimo (p : viajero w) (e : iterar (16+i) w=z)
    (a : arbol xs d z=true) (u : i≤d) : i=d ∧ w∈xs := by
  induction d generalizing i z with
  | zero =>
    have b : i=0 := by omega
    rw [b,add_zero] at e
    rw [arbol,←e,necesaria p,Bool.not_true,Bool.false_or,List.any_eq_true] at a
    obtain ⟨v,s,h⟩ := a
    rw [Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨b,(unica (origen h.1) p h.2) ▸ s⟩
  | succ d ih =>
    have g : z%3≠0 := e ▸ CodexBUmbralDeVentanas.despues p (by omega : 0<16+i)
    rw [arbol,Bool.or_eq_true,beq_iff_eq] at a
    have b := a.resolve_left g
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at b
    cases i with
    | zero =>
      rw [add_zero] at e
      have t := b.1.1
      rw [←e,necesaria p] at t
      contradiction
    | succ i =>
      have v : i=d ∧ w∈xs := by
        rw [←Nat.add_assoc,sumar,iterar,iterar,T] at e
        split at e
        · exact ih (by omega : iterar (16+i) w=2*z) b.1.2 (by omega)
        have h := b.2
        rw [show z%3=2 by omega] at h
        exact ih (by omega : iterar (16+i) w=(2*z-1)/3) h (by omega)
      exact ⟨by omega,v.2⟩

theorem evita_siempre (l : 2<z) (u : iterar d w=1) (f : evita d w z=true) (j : ℕ) :
    iterar j w≠z := by
  rcases le_total j d with t|t
  · exact sin f t
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le t
  clear t
  rw [sumar,u]
  have e : iterar n 1=1 ∨ iterar n 1=2 := by
    induction n with
    | zero => rw [iterar];exact Or.inl rfl
    | succ n ih =>
      rw [sumar,iterar,iterar]
      rcases ih with h|h <;> rw [h] <;> unfold T <;> decide
  omega

theorem datos (h : comprueba k=true) :
    viajero (fila k).a ∧ viajero (fila k).b ∧ iterar 44 (fila k).a=(fila k).z ∧
    iterar (fila k).j (fila k).b=T (fila k).z ∧
    (∀ j, iterar j (fila k).b≠(fila k).z) ∧
    ∀ w, viajero w → ∀ i≤44, iterar i w=(fila k).z → 44=i ∧ color (w%589824)=k := by
  simp only [comprueba,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨l,p⟩,f⟩,q⟩,g⟩,u⟩,v⟩,c⟩,t⟩,a⟩ := h
  refine ⟨origen p,origen q,f,g,evita_siempre l u v,?_⟩
  intro w s i b e
  have m : 16≤ i := le_of_not_gt fun o=>ausente t s (by omega : i≤15) e
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le m
  obtain ⟨r,j⟩ := ultimo s e a (by omega)
  exact ⟨by omega,beq_iff_eq.mp (List.all_eq_true.mp c _ j)⟩

end CodexBRestriccionDeColor
#print axioms CodexBRestriccionDeColor.ultimo
#print axioms CodexBRestriccionDeColor.datos
