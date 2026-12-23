import CodexBEntradaDeTodos

/- Codex B · La primera visita que pierde w determina toda su salida. -/
namespace CodexBUnaSalida
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBVisitaElegida
open CodexBEntradaDeTodos
open IgualdadIdentitaria (Identicos)
open scoped Classical
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x w z i j : ℕ}
set_option maxHeartbeats 1000000

theorem pierde (w : ℕ) : ∃ i, ¬Gana w i (iterar i w) :=
  ⟨45,fun p=>lt_irrefl _ p.plazo⟩

noncomputable def corte (w : ℕ) := Nat.find (pierde w)
noncomputable def punta (w : ℕ) := iterar (corte w) w
noncomputable def sigue (w : ℕ) := proyecta (punta w)
noncomputable def cita (w : ℕ) := edad (punta w)

theorem sale (w : ℕ) : ¬Gana w (corte w) (punta w) := Nat.find_spec (pierde w)
theorem plazo (w : ℕ) : corte w≤45 := Nat.find_min' (pierde w)
    (show ¬Gana w 45 (iterar 45 w) from fun p=>lt_irrefl _ p.plazo)

theorem dentro : Gana w i (iterar i w) ↔ i<corte w := by
  constructor
  · intro h
    by_contra! e
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
    exact sale w (prefijo h)
  intro h
  exact of_not_not (Nat.find_min (pierde w) h)

theorem anterior (g : Gana w i z) : i<corte w := by
  rw [←g.llega] at g
  exact dentro.mp g

theorem inicia (p : viajero w) : 0<corte w := anterior (cero p)

theorem relevo (p : viajero w) : Gana (sigue w) (cita w) (punta w) := by
  have h : Cubierto (punta w) := punto p _
  rw [sigue,proyecta,inmediato h]
  exact elegido h

theorem enlaza (p : viajero w) : viajero (sigue w) ∧ cita w≤corte w ∧
    cita w<corte (sigue w) ∧ iterar (cita w) (sigue w) = iterar (corte w) w := by
  have r := relevo p
  exact ⟨r.origen,r.fecha _ _ p rfl,anterior r,r.llega⟩

theorem misma (p : viajero w) : Identicos w (sigue w) :=
  (CodexBIdentidad.shortcut _ _).mpr ⟨_,_,(relevo p).llega.symm⟩

theorem paso (h : 0<x) :
    proyecta (T x)=proyecta x ∨ proyecta (T x)=sigue (proyecta x) := by
  by_cases q : Cubierto x
  · have g := elegido q
    have l := anterior g
    have e : T x = iterar (edad x+1) (elige x) := by
      rw [CodexBVisita.paso,g.llega]
    rw [e,(ganador g).1]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt l) with b|b
    · exact .inl (ganador (dentro.mpr b)).1
    exact .inr (by rw [←Nat.succ_eq_add_one,b];rfl)
  exact .inl (espera_paso h q)

end CodexBUnaSalida
#print axioms CodexBUnaSalida.plazo
#print axioms CodexBUnaSalida.dentro
#print axioms CodexBUnaSalida.inicia
#print axioms CodexBUnaSalida.enlaza
#print axioms CodexBUnaSalida.misma
#print axioms CodexBUnaSalida.paso
