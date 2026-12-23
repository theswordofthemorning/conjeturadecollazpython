import CodexBFechaDelRelevo

/- Codex B · Dos puntos bastan para excluir todos los competidores
   menores que 35655, con presupuestos de relojes distintos. -/
namespace CodexBFiltro35655
open Salidas (T iterar)
open QuinceMenos (pendientes)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedDePlazo (evita sin)
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false

def falta : ℕ → ℕ → Bool
  | 0,x => x==1 || x==2
  | n+1,x => (x==1 || x==2) || (x != 1243 && falta n (T x))
def bien (y : ℕ) := decide (35655≤y) || (evita 50 y 4724 && falta 196 y)

theorem revisa : pendientes.all bien=true := by decide +kernel
theorem cuantos : (pendientes.filter (fun y=>decide (y<35655))).length=402 :=
  by decide +kernel
theorem previo : iterar 157 35655=1243 := by decide +kernel
theorem siguiente : iterar 163 35655=4724 := by decide +kernel

attribute [local irreducible] T iterar pendientes
variable {x y i j n : ℕ}

theorem alterna (l : x=1 ∨ x=2) (i : ℕ) : iterar i x=1 ∨ iterar i x=2 := by
  induction i with
  | zero => rwa [iterar]
  | succ i ih =>
    rw [Salidas.sumar,iterar,iterar]
    rcases ih with h|h <;> rw [h] <;> decide +kernel

theorem no_ve (b : falta n y=true) (i : ℕ) : iterar i y≠1243 := by
  induction n generalizing i y with
  | zero =>
    simp only [falta,Bool.or_eq_true,beq_iff_eq] at b
    have := alterna b i
    omega
  | succ n ih =>
    simp only [falta,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at b
    rcases b with l|⟨d,e⟩
    · have := alterna l i
      omega
    cases i with
    | zero => rwa [iterar]
    | succ i => rw [iterar];exact ih e i

theorem ambos (p : viajero y) (v : y<35655) :
    falta 196 y=true ∧ evita 50 y 4724=true := by
  rw [viajero,Nat.mod_eq_of_lt (show y<589824 by omega)] at p
  have h := List.all_eq_true.mp revisa _ p
  simpa [bien,not_le.mpr v,and_comm] using h

theorem primera (p : viajero y) (v : y<35655) (l : i≤157) :
    iterar i 35655≠iterar j y := by
  intro h
  have e := CodexBEncuentroDieciseis.continua h (157-i)
  rw [Nat.add_sub_of_le l,previo] at e
  exact no_ve (ambos p v).1 _ e.symm

theorem segunda (p : viajero y) (v : y<35655) (l : i≤163) (t : j≤45) :
    iterar i 35655≠iterar j y := by
  rcases le_or_gt i 157 with a|a
  · exact primera p v a
  intro h
  have e := CodexBEncuentroDieciseis.continua h (163-i)
  rw [Nat.add_sub_of_le l,siguiente] at e
  exact sin (ambos p v).2 (by omega : j+(163-i)≤50) e.symm

end CodexBFiltro35655
#print axioms CodexBFiltro35655.cuantos
#print axioms CodexBFiltro35655.primera
#print axioms CodexBFiltro35655.segunda
