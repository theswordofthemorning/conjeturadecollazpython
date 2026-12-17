/- Selección finita sin contar dos veces una misma marca.
   Dos descartes independientes antes de aplicar el plazo. -/
import RegresoRapido
namespace SeleccionMarcas
open Salidas PalabrasExcursion PrimeraMarca MinimosTecho EsperaMarcas RegresoMarcas
variable {p q : Nat → Prop} {k b M X Y h : Nat}

theorem excluir (u : Muchos (k+b) p) (t : ¬Muchos (b+1) (fun x => p x ∧ ¬q x)) :
    Muchos k (fun x => p x ∧ q x) := by
  induction b generalizing p with
  | zero =>
    refine imagen (f:=id) u ?_ (fun _ _ _ _ e => e)
    intro x a
    refine ⟨a,Classical.byContradiction (fun w => t ?_)⟩
    exact ⟨fun _ => x,fun _ _ => ⟨a,w⟩,fun i j r s _ => by omega⟩
  | succ b ih =>
    by_cases g : ∀ x, p x → q x
    · exact imagen (f:=id) (RetornoExcursion.recortar u (by omega : k≤k+b.succ))
        (fun x a => ⟨a,g x a⟩) (fun _ _ _ _ e => e)
    have a : ∃ x, p x ∧ ¬q x := by
      apply Classical.byContradiction
      intro w
      exact g (fun x m => Classical.byContradiction (fun r => w ⟨x,m,r⟩))
    obtain ⟨x,r,s⟩ := a
    have bad : ¬Muchos (b+1) (fun y => (p y ∧ y≠x) ∧ ¬q y) := by
      intro v
      have z : Muchos 1 (fun y => y=x) :=
        ⟨fun _ => x,fun _ _ => rfl,fun i j c d _ => by omega⟩
      apply t
      apply imagen (f:=id) (unir v z (fun _ e h => e.1.2 h)) _ (fun _ _ _ _ e => e)
      rintro y (⟨⟨w,_⟩,n⟩|e)
      · exact ⟨w,n⟩
      · subst y; exact ⟨r,s⟩
    exact imagen (f:=id) (ih (RetornoExcursion.borrar u x) bad)
      (fun _ e => ⟨e.1.1,e.2⟩) (fun _ _ _ _ e => e)

def Visible (M X Y h a : Nat) :=
  (∃ x, 0<x ∧ x≤X ∧ Primera M x a) ∧ Regreso (27*a+20) Y h

theorem elegir (r : X≤M) :
    ∃ m v : Nat → Nat, ∀ a, Visible M X Y h a →
      Minimo M (m a) ∧ m a≤X ∧ Fecha M (m a) a (v a) := by
  have s (a : Nat) : ∃ x i, Visible M X Y h a → Minimo M x ∧ x≤X ∧ Fecha M x a i := by
    by_cases t : Visible M X Y h a
    · obtain ⟨y,u,w,b⟩ := t.1
      obtain ⟨x,e,l,i,d⟩ := MarcaAscendente.comparte b u (Nat.le_trans w r)
      exact ⟨x,i,fun _ => ⟨e,Nat.le_trans l w,d⟩⟩
    exact ⟨0,0,fun z => False.elim (t z)⟩
  exact ⟨fun a => Classical.choose (s a),fun a => Classical.choose (Classical.choose_spec (s a)),
    fun a => Classical.choose_spec (Classical.choose_spec (s a))⟩

theorem distinto {m v : Nat → Nat}
    (g : ∀ a, Visible M X Y h a → Minimo M (m a) ∧ m a≤X ∧ Fecha M (m a) a (v a))
    {a b : Nat} (p : Visible M X Y h a) (t : Visible M X Y h b) (e : m a=m b) : a=b := by
  have u : Primera M (m a) a := ⟨v a,(g a p).2.2⟩
  rw [e] at u
  exact DetectorTecho.unicoEvento u ⟨v b,(g b t).2.2⟩

end SeleccionMarcas
#print axioms SeleccionMarcas.excluir
#print axioms SeleccionMarcas.elegir
#print axioms SeleccionMarcas.distinto
