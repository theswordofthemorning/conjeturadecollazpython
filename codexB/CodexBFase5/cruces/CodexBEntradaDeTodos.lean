import CodexBVisitaElegida

/- Codex B · Se asigna a cada positivo un viajero equivalente.
   Si aún no está cubierto, avanza hasta el primer punto cubierto. -/
namespace CodexBEntradaDeTodos
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBVisitaElegida
open IgualdadIdentitaria (Identicos)
open scoped Classical
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x w z i : ℕ}

theorem llega (p : 0<x) : ∃ j, Cubierto (iterar j x) := by
  obtain ⟨j,h⟩ := CodexBUmbralDeVentanas.unidad x p
  exact ⟨j,.inr h⟩

noncomputable def espera (x : ℕ) := if p : 0<x then Nat.find (llega p) else 0
noncomputable def entrada (x : ℕ) := iterar (espera x) x
noncomputable def elige (z : ℕ) := if h : Cubierto z then (cubre h).choose else 0
noncomputable def edad (z : ℕ) :=
  if h : Cubierto z then (cubre h).choose_spec.choose else 0
noncomputable def proyecta (x : ℕ) := elige (entrada x)

theorem esta (p : 0<x) : Cubierto (entrada x) := by
  rw [entrada,espera,dite_eq_left p]
  exact Nat.find_spec (llega p)

theorem antes (p : 0<x) (q : Cubierto (iterar i x)) : espera x ≤ i := by
  rw [espera,dite_eq_left p]
  exact Nat.find_min' _ q

theorem elegido (h : Cubierto z) : Gana (elige z) (edad z) z := by
  rw [elige,edad,dite_eq_left h,dite_eq_left h]
  exact (cubre h).choose_spec.choose_spec

theorem positivo (h : Cubierto z) : 0<z := by
  rcases h with h|h
  · have := grande h
    omega
  omega

theorem inmediato (h : Cubierto z) : entrada z=z := by
  have n := antes (positivo h) (i:=0) (by rwa [iterar])
  rw [entrada,show espera z=0 by omega,iterar]

theorem ganador (g : Gana w i z) : proyecta z=w ∧ edad z = i := by
  have h := punto g.origen i
  rw [g.llega] at h
  rw [proyecta,inmediato h]
  exact unico (elegido h) g

theorem propio (p : viajero w) : proyecta w=w := (ganador (cero p)).1

theorem destino (p : 0<x) : viajero (proyecta x) ∧ Identicos x (proyecta x) := by
  have g := elegido (esta p)
  exact ⟨g.origen,(CodexBIdentidad.shortcut _ _).mpr ⟨_,_,g.llega.symm⟩⟩

theorem positivoT (p : 0<x) : 0<T x := by rw [T];split <;> omega

theorem fuera (p : 0<x) (q : ¬Cubierto x) : entrada (T x)=entrada x := by
  have h := esta p
  unfold entrada at *
  have f := esta (positivoT p)
  have l := antes p (i:=espera (T x)+1) (by rw [iterar];exact f)
  cases e : espera x with
  | zero => rw [e,iterar] at h;exact (q h).elim
  | succ i =>
    rw [e,iterar] at h
    have := antes (positivoT p) h
    rw [iterar,show espera (T x) = i by omega]

theorem espera_paso (p : 0<x) (q : ¬Cubierto x) : proyecta (T x)=proyecta x :=
  congrArg elige (fuera p q)

end CodexBEntradaDeTodos
#print axioms CodexBEntradaDeTodos.esta
#print axioms CodexBEntradaDeTodos.antes
#print axioms CodexBEntradaDeTodos.elegido
#print axioms CodexBEntradaDeTodos.inmediato
#print axioms CodexBEntradaDeTodos.ganador
#print axioms CodexBEntradaDeTodos.propio
#print axioms CodexBEntradaDeTodos.destino
#print axioms CodexBEntradaDeTodos.fuera
#print axioms CodexBEntradaDeTodos.espera_paso
