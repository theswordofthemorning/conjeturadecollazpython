/- Muchos mínimos separados bajo un techo que sí bajan por T.
   Se descartan sólo los que podrían ser menores que el final común. -/
import OrigenExcursion
namespace ExcursionFinita
open Salidas TechoTerminal MinimosTecho PalabrasExcursion OrigenExcursion
open BinomioExcursion

def cota (k w : Nat) := 19*3^(r k+w)
def BajaTras (M N m : Nat) := m≤N ∧ Minimo M m ∧
  (∃ n, iterar n m<m) ∧ (∀ n, iterar n m<m → ∃ i, i<n ∧ M<iterar i m)

theorem construccion (k l w : Nat) :
    Muchos (elegir l w) (fun m => m≤limite k l ∧ Minimo (alto k l) m ∧
      ∃ n, iterar n m<cota k w) := by
  obtain ⟨e,h,v⟩ := inyeccion (tope k l)
  have a := realiza (base k l) (paso k) l w (impar k)
  apply imagen (f:=fun u => e (fuente k l u)) a
  · rintro u ⟨b,y⟩
    have z := acotada b k
    obtain ⟨q,s,t,_⟩ := h _ z (supera k l u)
    obtain ⟨i,p⟩ := llegada q
    refine ⟨Nat.le_trans s z,t,i+l,?_⟩
    rw [sumar,p]
    exact RetornoExcursion.cota (bajo b k) y
  rintro u j ⟨b,_⟩ ⟨d,_⟩ q
  exact distintos (v _ _ (acotada b k) (acotada d k) (supera k l u) (supera k l j) q)

theorem suficientes {k l w B : Nat} (h : B+cota k w≤elegir l w) :
    Muchos B (fun m => cota k w≤m ∧ BajaTras (alto k l) (limite k l) m) := by
  have p := RetornoExcursion.quitar (RetornoExcursion.recortar (construccion k l w) h)
  refine imagen (f:=id) p ?_ (fun _ _ _ _ e => e)
  rintro m ⟨⟨b,g,n,a⟩,z⟩
  exact ⟨z,b,g,⟨n,Nat.lt_of_lt_of_le a z⟩,fun _ => excursion g⟩

end ExcursionFinita
#print axioms ExcursionFinita.construccion
#print axioms ExcursionFinita.suficientes
