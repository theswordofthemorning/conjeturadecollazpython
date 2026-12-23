import CodexBSiete
import CodexBPrecio27

/- Codex B · Las dos fechas exactas de la marca del primer 27. -/
namespace CodexBMarca27
open Salidas UnSigno CodexBIdentidad CodexBHojaV CodexBFiltroHoja CodexBIntervaloHoja
open CodexBPrecio27 CodexBControles
variable {d : ℕ}
set_option maxHeartbeats 1800000

theorem sola : Sola 58 27 := by
  refine ⟨by decide,by rw [datos.1];decide,?_⟩
  intro y l _ i g j _ h
  obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le g
  have t : iterar (j+k) y=46 := by rw [sumar,←h,←sumar,←r,datos.1]
  have u : owner 46=27 := by
    have p := ((CodexBVisita.exacta (by decide : 0<27)).mp primer27).1
    rwa [datos.1] at p
  have f : owner 46≤y := least ⟨_,t⟩
  have e : y=27 := by omega
  subst y
  have := unico t
  exact ⟨rfl,by omega⟩

theorem encuentro : ¬Sola 59 27 := fun h =>
  (by have t := (h.2.2 15 (by decide) (by decide) 59 le_rfl 1 (by decide)
        (by rw [datos.2.2.1];decide)).1
      omega)

theorem activa : Temprana 68 27 := by decide +kernel

theorem fin : ¬Temprana 69 27 := fun h =>
  ((by decide +kernel : iterar 69 27≤2).not_gt h.2.1)

theorem marca : Marca d 27 ↔ 59≤d ∧ d<69 := by
  constructor
  · intro h
    exact ⟨by by_contra! a;exact h.2 (bajo sola (by omega)),
      by by_contra! a;exact fin (antes h.1 a)⟩
  rintro ⟨a,b⟩
  exact ⟨antes activa (by omega),fun p=>encuentro (bajo p a)⟩

end CodexBMarca27

#print axioms CodexBMarca27.marca

