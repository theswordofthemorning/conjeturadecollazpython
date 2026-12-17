/- Del número de índices con regreso a una cota inferior para
   los mínimos que bajan antes del plazo indicado. -/
import SeleccionMarcas
namespace CaidaMarcas
open Salidas PalabrasExcursion MinimosTecho EsperaMarcas SeleccionMarcas
open DemoraDiadica TramosDisjuntos CapasPrefijos
variable {M X Y h l W q k n b c : Nat}

theorem transferir (r : X≤M) (u : Muchos (k+c+b) (Visible M X Y h))
    (y : Y<2^l) (p : M*acumulada l+2*2^l*2^l<M*(b+1))
    (g : 9*(M+1)≤2*2^W) (w : 3^q≤2^W)
    (s : bosque q W 0+(c+1)*borde W<(c+1)*n) :
    Muchos k (fun m => Minimo M m ∧ Y<m ∧ m≤X ∧ ∃ j, j<n+W+2+h ∧ iterar j m<m) := by
  obtain ⟨m,v,a⟩ := elegir (Y:=Y) (h:=h) r
  have d := @distinto M X Y h m v a
  have uno : Muchos (k+c) (fun i => Visible M X Y h i ∧ Y<m i) := by
    apply excluir u
    intro e
    have pequenos : Muchos (b+1) (fun x => Minimo M x ∧ x<2^l) := by
      refine imagen (f:=m) e ?_ (fun _ _ e t z => d e.1 t.1 z)
      rintro i ⟨t,z⟩
      exact ⟨(a i t).1,by omega⟩
    exact Nat.not_le.mpr p (MinimosPequenos.cantidad pequenos)
  have dos : Muchos k (fun i => (Visible M X Y h i ∧ Y<m i) ∧ v i<n+W) := by
    apply excluir uno
    rintro ⟨f,t,e⟩
    apply Nat.not_le.mpr s
    refine demora g w (fun i => m (f i)) f (fun i => v (f i)) ?_ e
    intro i z
    obtain ⟨⟨b,_⟩,j⟩ := t i z
    obtain ⟨c,_,l⟩ := a (f i) b
    exact ⟨by have := c.1; omega,c.2.1,l,by omega⟩
  refine imagen (f:=m) dos ?_ (fun _ _ e t z => d e.1.1 t.1.1 z)
  rintro i ⟨⟨t,b⟩,j⟩
  obtain ⟨c,z,e⟩ := a i t
  obtain ⟨l,f,u⟩ := t.2
  refine ⟨c,b,z,v i+2+l,by omega,?_⟩
  have marca : iterar (v i+2) (m i)=27*i+20 := by rw [sumar]; exact e.1.2
  rw [sumar,marca]
  exact Nat.lt_of_le_of_lt u b

end CaidaMarcas
#print axioms CaidaMarcas.transferir
