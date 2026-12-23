import CodexBUmbralExacto

/- Codex B · La llegada más temprana al extremo de la ventana da el
   mayor avance posible con un relevo más, incluso frente a cambios
   anticipados de viajero. Se admite todo plazo D, también cero. -/
namespace CodexBAlcanceDeUnRelevo
open Salidas (iterar sumar)
open CodexBEncuentroDieciseis (viajero continua)
open CodexBVentanaPorCortes (visto)
open scoped Classical
attribute [local irreducible] Salidas.T iterar QuinceMenos.pendientes

def ofrece (D z j : ℕ) := j=D ∨ (j<D ∧ ∃ w, viajero w ∧ iterar j w=z)
theorem hay (D z : ℕ) : ∃ j, ofrece D z j := ⟨D,Or.inl rfl⟩
noncomputable def fecha (D z : ℕ) := Nat.find (hay D z)
noncomputable def radio (D x : ℕ) : ℕ → ℕ
| 0 => D
| n+1 => let r := radio D x n
         r+(D-fecha D (iterar r x))

variable {D z x w j k i r n : ℕ}

theorem opcion (D z : ℕ) : ofrece D z (fecha D z) := Nat.find_spec (hay _ _)
theorem antes (p : viajero w) (l : j≤D) (h : iterar j w=z) : fecha D z≤ j := by
  apply Nat.find_min'
  rcases lt_or_eq_of_le l with a|a
  · exact Or.inr ⟨a,w,p,h⟩
  exact Or.inl a

theorem temprano : fecha D z<D ↔ visto D z := by
  constructor
  · intro l
    obtain ⟨_,w,p,e⟩ := (opcion D z).resolve_left l.ne
    exact ⟨w,p,_,l,e⟩
  rintro ⟨w,p,j,l,e⟩
  exact (antes p l.le e).trans_lt l

theorem crece (D x n : ℕ) : radio D x n≤ radio D x (n+1) := by rw [radio];omega

theorem margen (D x n : ℕ) : D≤ radio D x n ∧ radio D x n≤(n+1)*D := by
  induction n with
  | zero => simp [radio]
  | succ n ih =>
    rw [radio,add_mul (n+1),one_mul]
    omega

theorem gana (p : viajero x) (h : 45≤D) (n : ℕ) : D+n≤ radio D x n := by
  induction n with
  | zero => simp [radio]
  | succ n ih =>
    have l := (margen D x n).1
    have t : visto D (iterar (radio D x n) x) :=
      CodexBUmbralExacto.fechas.mpr h _ (CodexBUmbralDeVentanas.despues p (by omega))
    have v := temprano.mpr t
    rw [radio]
    omega

theorem extiende (p : viajero w) (a : i≤ radio D x k) (b : j≤D)
    (e : iterar i x=iterar j w) : i+(D-j)≤ radio D x (k+1) := by
  let r := radio D x k
  change i≤ r at a
  rw [radio]
  change i+(D-j)≤ r+(D-fecha D (iterar r x))
  by_cases u : j+(r-i)≤D
  · have f := (continua e (r-i)).symm
    rw [Nat.add_sub_of_le a] at f
    have v := antes p u f
    omega
  omega

theorem domina (p : viajero w) (a : i≤ radio D x k) (b : j≤D)
    (e : iterar i x=iterar j w) (n : ℕ) :
    i+(radio D w n-j)≤ radio D x (k+n+1) := by
  induction n with
  | zero => exact extiende p a b e
  | succ n ih =>
    let r := radio D w n
    change i+(r-j)≤ radio D x (k+n+1) at ih
    have l : j≤ r := b.trans (margen D w n).1
    have f := continua e (r-j)
    rw [Nat.add_sub_of_le l] at f
    rw [radio,←Nat.add_assoc k]
    change i+(r+(D-fecha D (iterar r w))-j)≤ radio D x (k+n+1+1)
    rcases opcion D (iterar r w) with g|⟨u,v,q,h⟩
    · have t := crece D x (k+n+1)
      omega
    have t := extiende q ih u.le (f.trans h.symm)
    omega

end CodexBAlcanceDeUnRelevo
#print axioms CodexBAlcanceDeUnRelevo.temprano
#print axioms CodexBAlcanceDeUnRelevo.gana
#print axioms CodexBAlcanceDeUnRelevo.extiende
#print axioms CodexBAlcanceDeUnRelevo.domina
