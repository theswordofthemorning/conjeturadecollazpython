import CodexBOrigenLigero
import CodexBRondasDeRelevo

/- Codex B · Cada fecha acumulada conserva el testigo de visita. -/
namespace CodexBAlcanceLigero
open CodexBSemillaLigera (K M)
open CodexBPuestoLigero (vale puesto)
open CodexBRondasDeRelevo
attribute [local irreducible] avance
variable {d z : ℕ}

theorem paso (l : d<28) : fila (d+1)=avance (fila d) := by
  match d with
  | 0 => exact paso1
  | 1 => exact paso2
  | 2 => exact paso3
  | 3 => exact paso4
  | 4 => exact paso5
  | 5 => exact paso6
  | 6 => exact paso7
  | 7 => exact paso8
  | 8 => exact paso9
  | 9 => exact paso10
  | 10 => exact paso11
  | 11 => exact paso12
  | 12 => exact paso13
  | 13 => exact paso14
  | 14 => exact paso15
  | 15 => exact paso16
  | 16 => exact paso17
  | 17 => exact paso18
  | 18 => exact paso19
  | 19 => exact paso20
  | 20 => exact paso21
  | 21 => exact paso22
  | 22 => exact paso23
  | 23 => exact paso24
  | 24 => exact paso25
  | 25 => exact paso26
  | 26 => exact paso27
  | 27 => exact paso28
  | n+28 => omega

theorem alcanza (l : d≤28) : vale M d (fila d) := by
  induction d with
  | zero => exact CodexBOrigenLigero.correcta
  | succ d ih =>
    rw [paso l,avance]
    exact CodexBPuestoLigero.correcta (by decide : 0<K) (by decide : 3*K≤2^26)
      (by decide : K≤2^24) (ih (by omega))

theorem visita (l : d≤28) (h : (fila d).testBit (z%M)=true) : puesto d z :=
  alcanza l z h

end CodexBAlcanceLigero
#print axioms CodexBAlcanceLigero.visita
