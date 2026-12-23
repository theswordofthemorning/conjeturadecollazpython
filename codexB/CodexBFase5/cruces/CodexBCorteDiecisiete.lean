import CodexBDosHuecosDeTritos
import CodexBTestigoPrecio

/- Codex B · Efecto de dieciséis impares seguidos en cualquier
   lugar del trayecto. Una fecha fija para todo el grupo en los
   cinco padres de peso 16. -/
namespace CodexBCorteDiecisiete
open Salidas (T iterar sumar)
open CodexBArranque (P)
open CodexBEncuentroDieciseis (viajero)
open CodexBCorteDeLaRed (libre llega conserva_minimo)
open CodexBRedDePlazo (grupo minimo)
open CodexBRelojSinCota (vista)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y j z r : ℕ}

theorem despues (h : 3^16∣z+1) : libre 17 (T z) := by
  apply CodexBDosHuecosDeTritos.dos
  rw [T]
  split
  · right
    have f : 2*(z/2)+1=z+1 := by clear h;omega
    exact f.symm ▸ h
  left
  have e : 2*((3*z+1)/2+1)=3*(z+1) := by clear h;omega
  have t : 3^17∣2*((3*z+1)/2+1) := by
    rw [e,show 17=16+1 by rfl,pow_succ']
    exact mul_dvd_mul (dvd_refl _) h
  exact (show Nat.Coprime (3^17) 2 by decide +kernel).dvd_of_dvd_mul_left t

theorem principio (h : 65536∣x+1) : libre 17 (iterar 17 x) := by
  obtain ⟨m,g⟩ := h
  cases m with
  | zero => omega
  | succ a =>
    have e : x=2^16*(a+1)-1 := by omega
    rw [(CodexBMedioPorPar.paso 16 x).1]
    apply despues
    rw [e,(CodexBTestigoPrecio.unos _ _).1]
    exact dvd_mul_right _ _

theorem cualquier_fecha (h : 65536∣iterar j x+1) : libre 17 (iterar (j+17) x) := by
  rw [sumar]
  exact principio h

theorem cita (p : viajero x) (h : 65536∣iterar j x+1) (a : grupo 17 x y) :
    viajero y ∧ ∃ d≥17, iterar d y = iterar (j+17) x :=
  llega p (cualquier_fecha h) a

theorem espera (p : viajero x) (h : 65536∣iterar j x+1)
    (l : ¬vista x (j+17)) : minimo 17 x :=
  conserva_minimo p (cualquier_fecha h) l

def cinco (r : ℕ) := r=65535 ∨ r=262143 ∨ r=327679 ∨ r=458751 ∨ r=524287

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
theorem padres (a : cinco r) : CodexBArranque.Padre r := by
  rcases a with rfl|rfl|rfl|rfl|rfl <;> rw [CodexBArranque.Padre] <;> decide +kernel

theorem todos (a : cinco r) (t : ℕ) :
    viajero (P r t) ∧ libre 17 (iterar 17 (P r t)) := by
  have u := CodexBNudoDeV.dentro (padres a) t
  refine ⟨by unfold viajero;rw [u.2];exact u.1,principio ?_⟩
  unfold P
  rcases a with rfl|rfl|rfl|rfl|rfl <;> omega

theorem punto (a : cinco r) (t : ℕ) (g : grupo 17 (P r t) y) :
    viajero y ∧ ∃ d≥17, iterar d y = iterar 17 (P r t) :=
  llega (todos a t).1 (todos a t).2 g

theorem sin_plazo (a : cinco r) (t : ℕ) (l : ¬vista (P r t) 17) :
    minimo 17 (P r t) :=
  conserva_minimo (todos a t).1 (todos a t).2 l

theorem no_cierra (a : cinco r) (E : ℕ → Prop)
    (largas : ∀ n, ∃ t, E t ∧ ¬vista (P r t) n) :
    ¬∀ t, E t → ¬minimo 17 (P r t) := by
  obtain ⟨t,h,l⟩ := largas 17
  exact fun p=>p t h (sin_plazo a t l)

end CodexBCorteDiecisiete
#print axioms CodexBCorteDiecisiete.cita
#print axioms CodexBCorteDiecisiete.espera
#print axioms CodexBCorteDiecisiete.punto
#print axioms CodexBCorteDiecisiete.sin_plazo
#print axioms CodexBCorteDiecisiete.no_cierra
