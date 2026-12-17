/- Cada conjunto finito de éxitos da al menos otros tantos
   terminales adicionales de la misma componente. -/
import RegistroCadena
namespace CantidadRegistros
open Salidas PalabrasExcursion EmparejarFuente EmparejarTecho
open MinimosTecho RecordGanancia RegistroCadena
variable {m M h S j r : Nat}

def Util (m h S i : Nat) := i≤h ∧ Exito m i ∧
  3*2^i≤3^cuenta i m ∧ 3^cuenta i m*(2*2^h)<S*2^i

def Adicional (M m S x : Nat) := m<x ∧ x<S ∧ Nodo x ∧
  TechoTerminal.Red M m x ∧ ¬Circuito M x

theorem aportar (g : Minimo M m) (d : iterar j m<m) (b : m<2^h) (u : S≤M)
    (a : Muchos r (Util m h S)) : Muchos r (Adicional M m S) := by
  obtain ⟨f,p,w⟩ := a
  have z (i : Nat) : ∃ x, i<r → x<S ∧ ∃ n, iterar (f i) m=36*n+26 ∧ Extra M m n x := by
    by_cases l : i<r
    · obtain ⟨v,e,t,y⟩ := p i l
      obtain ⟨n,x,a₁,a₂,a₃⟩ := exito g d v b u e t y
      exact ⟨x,fun _ => ⟨a₂,n,a₁,a₃⟩⟩
    exact ⟨0,fun l' => False.elim (l l')⟩
  let y := fun i => Classical.choose (z i)
  have propiedades (i : Nat) (l : i<r) :
      y i<S ∧ ∃ n, iterar (f i) m=36*n+26 ∧ Extra M m n (y i) :=
    Classical.choose_spec (z i) l
  refine ⟨y,?_,?_⟩
  · intro i l
    obtain ⟨t,n,_,_,q,s⟩ := propiedades i l
    exact ⟨q,t,s⟩
  intro i k l v e
  obtain ⟨_,n,a₁,a₂⟩ := propiedades i l
  obtain ⟨_,o,b₁,b₂⟩ := propiedades k v
  rw [e] at a₂
  rw [distinto a₂ b₂] at a₁
  have pos : 0<m := by have := g.1; omega
  apply w _ _ l v
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt fun q => by
      have := mayor (p i l).2.1.1 pos q
      omega
  exact Nat.le_of_not_lt fun q => by
    have := mayor (p k v).2.1.1 pos q
    omega

theorem separar {x y : Nat} (g : Minimo M m) (p : Adicional M m S x)
    (w : Minimo M y) (q : Adicional M y S x) : m=y :=
  Nat.le_antisymm (g.2.2 _ (.unir p.2.2.2.1 (.vuelta q.2.2.2.1)))
    (w.2.2 _ (.unir q.2.2.2.1 (.vuelta p.2.2.2.1)))

theorem perder {x : Nat} (p : Adicional M m S x) : ¬Minimo M x :=
  fun g => Nat.not_le.mpr p.1 (g.2.2 _ (.vuelta p.2.2.2.1))

end CantidadRegistros
#print axioms CantidadRegistros.aportar
#print axioms CantidadRegistros.separar
#print axioms CantidadRegistros.perder
