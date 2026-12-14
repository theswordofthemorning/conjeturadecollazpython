/- Dos selecciones distintas de residuos para las reuniones. -/
import BandaEscalas

namespace Banda
open Salidas Copa SaltoTrece

def Permiso (p : Bool) (m : Nat) : Prop :=
  (p=true ∧ (m%5=0 ∨ m%5=2 ∨ m%5=3)) ∨ (p=false ∧ m%5≠0)

def Criba (p : Bool) (Y : Nat) : Prop :=
  ∀ m, m%2=1 → Y≤m → m≤2359296*Y → Permiso p m → Une m (2*m)

theorem alterna {a b : Nat} (ha : 0<a) (h : Une a (2*a))
    (hb : b=2*a ∨ b=3*a) : Une a b := by
  rcases hb with rfl|rfl
  · exact h
  · exact h.encadena (doble_triple a ha)

theorem directa {a b : Nat}
    (hh : a%4=1 ∧ (b=2*a ∨ b=3*a)) : Une a b :=
  alterna (by omega) (comun a (by omega) (fun h => by omega)) hh.2

theorem permitida {p : Bool} {Y a b : Nat} (h : Criba p Y) (t u : Nat)
    (hh : a=2^t*u ∧ (b=2*a ∨ b=3*a) ∧ u%2=1 ∧
      Y≤3^t*u ∧ 3^t*u≤2359296*Y ∧ Permiso p (3^t*u)) : Une a b := by
  obtain ⟨rfl,hb,hu,hl,hr,hp⟩ := hh
  have h1 := h _ (by rw [Nat.mul_mod,Nat.pow_mod,hu]; simp) hl hr hp
  have h2 := mover t (2*u) (by omega)
  rw [Nat.mul_left_comm (2^t), Nat.mul_left_comm (3^t)] at h2
  exact alterna (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
    ((mover t u (by omega)).encadena (h1.encadena h2.inv)) hb

end Banda
