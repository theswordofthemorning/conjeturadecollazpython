import CodexBRellenoLigero

/- Codex B · Alcance de los 5090 padres de peso bajo. Las fechas
   se cuentan desde el viajero concreto, no desde un residuo. -/
namespace CodexBFaltaUnaClase
open CodexBFranjasTernarias (uno bit_uno bit_liston liston)
open CodexBSemillaLigera (M)
open CodexBRondasDeRelevo (fila28)
open CodexBMapaDeBits (origen)
open CodexBBuscaDeRelevos (lote revisa prueba0)
open CodexBRellenoLigero
open CodexBPuestoLigero (puesto)
open CodexBRutasDeRelevo (excepcion cubre)
attribute [local irreducible] fila28 extras lote
variable {z i : ℕ}

theorem bloque (b : (lote i).testBit (z%M)=true) : puesto 28 z ∨ excepcion z := by
  rw [lote] at b
  obtain ⟨⟨r,u⟩,g⟩ := origen b
  simp only [revisa] at g
  split at g
  · rename_i h
    have e := Option.some.inj g
    subst r
    exact cubre (h:=0) (Nat.mod_lt _ (by decide : 0<M)) (Nat.mod_mod z M).symm h
  contradiction

theorem todos (b : extras.testBit (z%M)=true) : puesto 28 z ∨ excepcion z := by
  simp only [extras,or_assoc,Nat.testBit_or,Bool.or_eq_true,
    prueba0,prueba1,prueba2,prueba3,prueba4,prueba5,prueba6,prueba7,prueba8,prueba9,prueba10,prueba11,prueba12,prueba13,prueba14,prueba15] at b
  rcases b with g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g <;> exact bloque g

theorem alcance (h : z%3≠0) : puesto 28 z ∨ excepcion z := by
  have u : (uno M).testBit (z%M)=true := bit_uno.mpr (Nat.mod_lt _ (by decide))
  have t := (congrArg (fun x=>Nat.testBit x (z%M)) todas).trans u
  simp only [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true] at t
  rcases t.1 with (g|g)|g
  · exact Or.inl (CodexBAlcanceLigero.visita (le_refl 28) g)
  · exact todos g
  have v := bit_liston g
  rw [Nat.mod_mod_of_dvd _ (by decide : 3∣M)] at v
  omega

end CodexBFaltaUnaClase
#print axioms CodexBFaltaUnaClase.alcance
