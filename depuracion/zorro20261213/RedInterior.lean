/- Sólo queda un prefijo completo por destino exterior. La inducción
   desciende en la fecha testigo y admite ciclos entre índices. -/
import PasoInterior
namespace RedInterior
open Salidas TerminalesHuella RedHuellas ComponenteTerminal MaximoFibra
open RetornoElegido PasoInterior

inductive Simple (L H : Nat) : Nat → Nat → Prop where
  | inicial {x s : Nat} : Admite L x → Hoja x s → Simple L H x s
  | interior {l j t : Nat} : Admite L (9*l+2) → Primero l j t →
      Admite L (9*j+2) → Simple L H (9*l+2) (9*j+2)
  | exterior {j x s : Nat} : Maximo L H j x → ¬Admite L (9*j+2) →
      Hojas H x s → Simple L H x s
  | vuelta {x y : Nat} : Simple L H x y → Simple L H y x
  | unir {x y z : Nat} : Simple L H x y → Simple L H y z → Simple L H x z

variable {L h H i x y s : Nat}

theorem comprimir (w : Admite L x) (k : i≤H) (p : Hoja (iterar i x) s) :
    Simple L H x s := by
  induction i using Nat.strongRecOn generalizing x with
  | ind i ih =>
    obtain ⟨j,g⟩ := clasificar w
    by_cases a : Admite L (9*j+2)
    case neg =>
      obtain ⟨z,d⟩ := MaximoFibra.existe g H
      obtain ⟨b,u⟩ := hay (admitePos w)
      have m := (d.2 x g).1
      have r : Hojas H x b := ⟨0,Nat.zero_le _,u⟩
      exact .unir (.inicial w u) (.unir (.vuelta (.exterior d a (m _ r)))
        (.exterior d a (m _ ⟨i,k,p⟩)))
    obtain ⟨l,t,rfl,v⟩ := g.2
    have y := Simple.interior (H:=H) w v a
    by_cases r : i≤t
    · rcases hasta v r p with b|b
      · exact .inicial w b
      exact .unir y (.inicial a b)
    have b := v.1
    have q : Hoja (iterar (i-t) (9*j+2)) s := by
      rw [← v.2.1,← sumar,show t+(i-t)=i by omega]
      exact p
    exact .unir y (ih (i-t) (by omega) a (by omega) q)

theorem equivalencia (m : 13≤h) (k : 6*h/5≤H) :
    Simple (2^(h+1)) H x y ↔ Red (2^(h+1)) H x y := by
  constructor
  · intro u
    induction u with
    | inicial w p =>
      obtain ⟨_,a,b⟩ := w
      exact .hoja a b ⟨0,Nat.zero_le _,p⟩
    | interior w v a => exact enlace w v m k a
    | exterior d _ p =>
      obtain ⟨_,a,b⟩ := d.1.1
      exact .hoja a b p
    | vuelta _ ih => exact .vuelta ih
    | unir _ _ ih ij => exact .unir ih ij
  intro u
  induction u with
  | hoja a b p =>
    obtain ⟨i,r,t⟩ := p
    exact comprimir ⟨_,a,b⟩ r t
  | vuelta _ ih => exact .vuelta ih
  | unir _ _ ih ij => exact .unir ih ij

end RedInterior
#print axioms RedInterior.comprimir
#print axioms RedInterior.equivalencia
