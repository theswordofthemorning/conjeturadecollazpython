/- La misma barrera de altura y el mismo exponente de abundancia
   admiten una cota de tiempo sublineal en el tamaño X. -/
import EscalaPlazo
namespace TodoPlazo
open Salidas MinimosTecho PalabrasExcursion TodoTecho EscalasExcursion PlazoTecho EscalaPlazo

def ConPlazo (X m : Nat) := Excursion X m ∧ ∃ j, j^25<X^12 ∧ iterar j m<m

theorem todo {X : Nat} (g : N 2048≤X) : ∃ b, X^16<b^25 ∧ Muchos b (ConPlazo X) := by
  obtain ⟨k,a,h,v⟩ := escala g
  have z := Nat.le_of_lt v
  have d := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left z _) (TodoTecho.margen a).1
  have u := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left z _) (EscalaPlazo.margen a)
  have r := familia (by omega : 100≤k)
  refine ⟨D k,u,imagen (f:=id) r ?_ (fun _ _ _ _ e => e)⟩
  rintro m ⟨b,c,j,q,o⟩
  have w := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left q (by decide : 25≠0)) (tiempo k)
  exact ⟨traslado h d ⟨b,c,⟨j,o⟩,fun _ => excursion c⟩,j,
    Nat.lt_of_lt_of_le w (Nat.pow_le_pow_left h _),o⟩

end TodoPlazo
#print axioms TodoPlazo.todo
