import CodexBComunes18
import CodexBHuecoDieciocho

/- Codex B · Exactitud del reloj común de los padres a peso 18.
   Basta uno de los residuos con dieciséis pasos impares iniciales
   para que un reloj más corto pierda alguna llegada. -/
namespace CodexBOptimo18
open Salidas Reinicios CodexBResiduoTrazo CodexBRelojMixto CodexBComunes18
open CodexBPerfilReloj CodexBHuecoDieciocho
variable {d r : ℕ}

theorem preciso (l : r<589824) (g : peso 16 r=16) :
    Todos 16 2 r d 18 ↔ 238977≤d := by
  constructor
  · intro h
    by_contra! p
    exact anterior (relaja (necesario h l g) le_rfl (by omega : d-16≤238960))
  intro q
  exact dieciocho q _ l

theorem exacto : Universal 16 2 d 18 ↔ 238977≤d := by
  refine ⟨fun h=>?_,dieciocho⟩
  exact (preciso (r:=65535) (by decide) (by decide +kernel)).mp (h _ (by decide))

theorem conjunto (S : Set ℕ) (h : ∀ r∈S, r<589824) (u : ∃ r∈S, peso 16 r=16) :
    (∀ r∈S, Todos 16 2 r d 18) ↔ 238977≤d := by
  obtain ⟨r,p,g⟩ := u
  exact ⟨fun f=>(preciso (h r p) g).mp (f r p),fun l i t=>dieciocho l i (h i t)⟩

theorem padres (S : Set ℕ) (h : ∀ r∈S, r<589824) (u : 65535∈S) :
    (∀ r∈S, Todos 16 2 r d 18) ↔ 238977≤d :=
  conjunto S h ⟨65535,u,by decide +kernel⟩

end CodexBOptimo18

#print axioms CodexBOptimo18.preciso
#print axioms CodexBOptimo18.exacto
#print axioms CodexBOptimo18.padres

