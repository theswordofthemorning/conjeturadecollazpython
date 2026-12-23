import CodexBCincoNiveles

/- Codex B · Las treinta elecciones. Para pesos de 12 a 16 la
   salida siempre cae en una de 159 clases de siete tritos. -/
namespace CodexBSufijosProtegidos
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (Padre)
open CodexBCincoNiveles (elige serie)
open CodexBOncePasosDeV (sirve)
open CodexBUltimoBrazo (V)
open CodexBRestosDeEntrada (veintiocho)
open CodexBCincoCopias (Valida)
open QuinceMenos (pendientes)
set_option maxHeartbeats 150000000
set_option maxRecDepth 60000
set_option Elab.async false
variable {p g i r x : ℕ}

def vistos (p : ℕ) : ℕ := match p with
  | 12 => 0x148101009100045024048240008008900228220044220040201001040905229000001224028245049008001209160041024028a41048000a00a0d029041200008864005048808229008240020008a44a0010800000100024100100
  | 13 => 0x114800000810004102004804000000810020800004400004000100004010020800000022002024004100800120010004002400084000000000020800804020000004000104080020900020002000880080000000000000000000000
  | 14 => 0x100800000000004102000804000000000020000000000000000000000000000800000002000000000000800000010004000000080000000000000800004000000004000004000020000020002000000080000000000000000000000
  | 15 => 0x100000000000000000000004000000000020000000000000000000000000000000000000000000000000000000010000000000000000000000000000004000000000000004000020000000000000000000000000000000000000000
  | 16 => 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0
def revisa (r : ℕ) := decide (peso 16 r=11) ||
    (vistos (peso 16 r)).testBit (iterar 16 r%729)
def k (g q : ℕ) := (g+729-q%729)*236%729
def destino (p g q : ℕ) := (iterar 11 q+3^(18-p)*k g q-1)/3
def verifica (p g : ℕ) := !((vistos p).testBit g) ||
    [0,1,3,6,7].all fun i=>serie (destino p g (elige p i))

theorem tabla (l : 11≤p) (h : p≤16) (a : Valida i) : sirve p (elige p i) (3*i+1) := by
  interval_cases p <;> rcases a with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem residuos : pendientes.all revisa=true := by decide +kernel
theorem distintos : [12,13,14,15,16].all (fun p=>(List.range 729).all (verifica p))=true := by
  decide +kernel
theorem sin_larga : (List.range 2187).all
    (fun x=> !(serie x) || decide (V x%6561∉veintiocho))=true := by decide +kernel
theorem cuantas : ((List.range 2187).filter serie).length=159 := by decide +kernel
attribute [local irreducible] T iterar peso pendientes
set_option maxRecDepth 5800

theorem todas (a : Padre r) (l : 12≤peso 16 r) (h : Valida i) :
    serie (destino (peso 16 r) (iterar 16 r%729) (elige (peso 16 r) i))=true := by
  have w := CodexBTrazo.cota 16 r
  have u := List.all_eq_true.mp residuos _ a
  rw [revisa,decide_eq_false (by omega : peso 16 r≠11),Bool.false_or] at u
  have b : peso 16 r∈([12,13,14,15,16] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  have d := List.all_eq_true.mp (List.all_eq_true.mp distintos _ b) (iterar 16 r%729)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [verifica,u,Bool.not_true,Bool.false_or] at d
  exact List.all_eq_true.mp d _ (by simpa [Valida] using h)

theorem excluye (a : serie x=true) : V x%6561∉veintiocho := by
  have f := List.all_eq_true.mp sin_larga (x%2187) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have g : serie (x%2187)=true := by unfold serie at *;rwa [Nat.mod_mod]
  rwa [g,Bool.not_true,Bool.false_or,decide_eq_true_eq,
    show V (x%2187)%6561=V x%6561 by unfold V;omega] at f

end CodexBSufijosProtegidos
#print axioms CodexBSufijosProtegidos.tabla
#print axioms CodexBSufijosProtegidos.cuantas
#print axioms CodexBSufijosProtegidos.todas
#print axioms CodexBSufijosProtegidos.excluye
