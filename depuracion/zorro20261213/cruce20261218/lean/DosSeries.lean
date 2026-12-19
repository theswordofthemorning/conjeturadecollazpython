import Censo
import Letras

namespace Letras
open QuinceMenos Cota IgualdadIdentitaria

def grupo (a : Bool) := pendientes.filter (fun r => marca (x0 r) == a)

set_option maxRecDepth 85000
set_option maxHeartbeats 0

theorem serieA : Raices.hist ((grupo true).map Raices.inicial) =
    (1055,715,270,60,5,0,0) := by decide +kernel

theorem serieB : Raices.hist ((grupo false).map Raices.inicial) =
    (1570,1750,980,325,65,5,0) := by decide +kernel

theorem reparto (s : List ℕ) (F : ℕ → Bool → ℕ) :
    (s.map (fun r => F (Raices.inicial r) (marca (x0 r)))).sum =
    ((s.filter fun r => marca (x0 r) == true).map (fun r => F (Raices.inicial r) true)).sum +
    ((s.filter fun r => marca (x0 r) == false).map (fun r => F (Raices.inicial r) false)).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    cases he : marca (x0 a) <;> simp [he,ih,add_left_comm,add_assoc]

theorem entrada (F : ℕ → Bool → ℕ) :
    (pendientes.map (fun r => F (Raices.inicial r) (marca (x0 r)))).sum =
      (1055*F 11 true + 715*F 12 true + 270*F 13 true + 60*F 14 true +
      5*F 15 true + 0*F 16 true) +
      (1570*F 11 false + 1750*F 12 false + 980*F 13 false + 325*F 14 false +
      65*F 15 false + 5*F 16 false) := by
  have a := Raices.suma_hist (fun i => F i true) _ serieA
  have b := Raices.suma_hist (fun i => F i false) _ serieB
  rw [List.map_map] at a b
  rw [reparto]
  exact congrArg₂ (· + ·) a b

#print axioms serieA
#print axioms serieB
#print axioms entrada
end Letras
