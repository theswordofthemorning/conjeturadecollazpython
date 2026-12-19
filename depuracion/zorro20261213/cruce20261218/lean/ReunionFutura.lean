import MomentoFuturo
import NaturalMinimo

/-!
  Marginal común de las dos leyes. Dos mínimos visitados pueden
  alimentar el mismo átomo de reunión incluso si difieren.
-/
namespace Futuro
open Finset Filter Topology CollatzLocal CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage Ceiling
open Raices IgualdadIdentitaria Ratón.Tronco
open scoped Classical
noncomputable section
variable {a b c d e i j k m n x y z B D H K M N T : ℕ}
variable {p q ε : ℝ} {F G : ℕ → Prop} {S U : Finset ℕ}
set_option exponentiation.threshold 1000000

theorem por_color (F : ℕ → Prop) : prob (Color F)=ley F := by
  apply determina _ (limite _)
  have he : Color F = fun x => Color F (minimo x) := by
    ext x
    exact ⟨color_estable _ _ _ (identicos.mp (mismo x)),
      color_estable _ _ _ (identicos.mp (identicos_symm (mismo x)))⟩
  conv_lhs => rw [he]
  exact densidad (Color F)

theorem descomposicion (F : ℕ → Prop) : HasSum (termino (Color F)) (ley F) := by
  rw [← por_color]
  exact serie _

theorem por_atomo (hm : Minimo m) : prob (Identicos m)=atomo m := by
  have he : Identicos m = Color (·=m) := by
    ext x
    exact ⟨fun h => ⟨m,hm,rfl,identicos_symm h⟩,by
      rintro ⟨b,_,rfl,h⟩
      exact identicos_symm h⟩
  rw [he,por_color]
  rfl

theorem solo_uno : peso 1 = atomo 1 := by
  have he : (fun x => minimo x=1) = LlegaA1 := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi⟩ := (igualdad.mp h).2
      exact (llega_a_1_iff _).mpr (identicos.mpr ⟨i,0,hi⟩)
    intro h
    have hi := (llega_a_1_iff _).mp h
    have hp : periodo 1 := ⟨3,by decide,rfl⟩
    exact igualdad.mpr ⟨nunca_baja uno hi,toca hp hi⟩
  have h := fijo 1
  rw [he] at h
  exact determina h destino

theorem corte_padre {r : ℕ} (hr : r ∈ padres) :
    prob (Auditoria.Marca MF r) = carga r := by
  have he : (fun x => Auditoria.Marca MF r (minimo x)) = Auditoria.Marca MF r := by
    ext x
    constructor
    · rintro ⟨t,ht,hx⟩
      exact ⟨t,ht,identicos.mp (identicos_trans (mismo x) (identicos.mpr hx))⟩
    rintro ⟨t,ht,hx⟩
    exact ⟨t,ht,identicos.mp (identicos_trans (identicos_symm (mismo x)) (identicos.mpr hx))⟩
  have h := densidad (Auditoria.Marca MF r)
  rw [he] at h
  exact determina h (Raices.marca hr)

theorem criterio_padre (datos : Datos) {r : ℕ} (hr : r ∈ padres) :
    Auditoria.Retira MF r ↔ ∀ b, Bottom b → ¬Auditoria.Marca MF r b := by
  rw [← Raices.retira hr,←corte_padre hr]
  have hv : 0≤prob (Auditoria.Marca MF r) :=
    ge_of_tendsto (densidad _ 1 0 (by decide)) (Eventually.of_forall fun _ => by positivity)
  rw [show prob (Auditoria.Marca MF r)=0 ↔ ¬0<prob (Auditoria.Marca MF r) by
    constructor <;> intro h <;> linarith,positiva datos]
  simp

#print axioms por_color
#print axioms descomposicion
#print axioms por_atomo
#print axioms solo_uno
#print axioms corte_padre
#print axioms criterio_padre
end
end Futuro
