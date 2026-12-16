/- Se conservan todos los lados como vértices, con una incidencia inicial.
   Sólo el representante por destino necesita el prefijo completo. -/
import MaximoFibra
namespace RedFibraTotal
open ComponenteTerminal TerminalesHuella RedHuellas MaximoFibra

inductive Resume (L H : Nat) (f : Nat → Nat) : Nat → Nat → Prop where
  | inicio {x : Nat} : Admite L x → Resume L H f x (f x)
  | entero {j x s : Nat} : Maximo L H j x → Hojas H x s → Resume L H f x s
  | vuelta {x y : Nat} : Resume L H f x y → Resume L H f y x
  | unir {x y z : Nat} : Resume L H f x y → Resume L H f y z → Resume L H f x z

variable {L H x y s : Nat} {f : Nat → Nat}

theorem comprimir (q : Selector f) (p : Red L H x y) : Resume L H f x y := by
  induction p with
  | @hoja l x s k a v =>
    have u : Admite L x := ⟨l,k,a⟩
    obtain ⟨j,h⟩ := clasificar u
    obtain ⟨z,g⟩ := existe h H
    have b := (g.2 x h).1
    have o : Hojas H x (f x) := ⟨0,Nat.zero_le _,q x (admitePos u)⟩
    exact .unir (.inicio u) (.unir (.vuelta (.entero g (b _ o))) (.entero g (b _ v)))
  | vuelta _ ih => exact .vuelta ih
  | unir _ _ ih ij => exact .unir ih ij

theorem expandir (q : Selector f) (p : Resume L H f x y) : Red L H x y := by
  induction p with
  | @inicio x u =>
    obtain ⟨l,k,a⟩ := u
    exact .hoja k a ⟨0,Nat.zero_le _,q x (positivoLado a)⟩
  | entero g v =>
    obtain ⟨l,k,a⟩ := g.1.1
    exact .hoja k a v
  | vuelta _ ih => exact .vuelta ih
  | unir _ _ ih ij => exact .unir ih ij

theorem equivalencia (q : Selector f) : Resume L H f x y ↔ Red L H x y :=
  ⟨expandir q,comprimir q⟩

end RedFibraTotal
#print axioms RedFibraTotal.equivalencia
