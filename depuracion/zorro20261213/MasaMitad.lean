/- La obstrucción se puede buscar sólo entre los nuevos índices. -/
import MitadNueva
import UmbralPersistencia
namespace MitadNueva
open IndiceOnce.Conos InduccionImpares Salidas Copa

variable {p q D A B C K d H y : Nat} {c : Nat → Nat}
theorem cota (w : Pesos p q D A B C) (t : Tabla D A B C K c)
    (g : y%9=2) (z : 4*y≤27*d) :
    (3*(27*d))^p < (5*K*masa (524288*d) H y)^q*(8*y)^p :=
  UmbralPersistencia.cotaCubierta (L:=524288*d) (H:=H) (f:=Nueva (524288*d) H y)
    (fun _ h u _ e => extremo h u e) w t g z (by omega)

theorem incondicional (g : y%9=2) (z : 4*y≤27*d) :
    (3*(27*d))^3 < (9335*masa (524288*d) H y)^5*(8*y)^3 := by
  have w : Pesos 3 5 16777216 7302707 14117462 21398072 :=
    ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact cota w (todasFilas pequena) g z

theorem conFilas {t : Nat} {f : Nat → Nat}
    (r : Finita t 16777216 4751659 12912955 24264030 K f)
    (g : y%9=2) (z : 4*y≤27*d) :
    (3*(27*d))^91 < (5*K*masa (524288*d) H y)^100*(8*y)^91 :=
  cota noventaUno (todasFilas r) g z

theorem suficiente (w : Pesos p q D A B C) (t : Tabla D A B C K c)
    (alto : ∀ v, 0<v → Elegido v → ∃ d H M,
      4*origen v≤27*d ∧
      (5*K*M)^q*(8*origen v)^p≤(3*(27*d))^p ∧ (¬Menor v (524288*d) H → masa (524288*d) H (origen v)≤M)) :
    ∀ x, 0<x → Llega x := by
  intro x s
  apply Classical.byContradiction
  intro b
  obtain ⟨v,h,e,_,a⟩ := UmbralPersistencia.existeMinimo s b
  obtain ⟨d,H,M,z,j,k⟩ := alto v h e
  have d := cota (H:=H) w t (show origen v%9=2 by unfold origen; split <;> omega) z
  exact Nat.not_lt_of_ge (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (k (a _ H))) _)) j) d

end MitadNueva
#print axioms MitadNueva.cota
#print axioms MitadNueva.incondicional
#print axioms MitadNueva.conFilas
#print axioms MitadNueva.suficiente
