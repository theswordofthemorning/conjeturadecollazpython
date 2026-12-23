import CodexBControlLista
import QuinceMenos

/- Codex B · Un índice idéntico para los 6800 orígenes de la lista
   de QuinceMenos, más los dos extremos del intervalo. -/
namespace CodexBFilaDePadres
open Salidas Reinicios CodexBCarriles QuinceMenos
set_option maxRecDepth 65536
set_option maxHeartbeats 90000000
set_option Elab.async false

def t₀ : ℕ := 377698467179087119084300348713027164242797489160749760007438000453935912416011529959216698505936242272271478645
def z₀ : ℕ := 3378957967929334020351279442458277680683752156927176516451735253241856225602467276905817017162964

def test (l : List ℕ) := pruebaLista l 589824 (589824*t₀) 386 z₀ 202
def Todos (l : List ℕ) := ∀ r∈l, iterar 386 (589824*t₀+r)=z₀ ∧ peso 386 (589824*t₀+r)=202
def tramo (i : ℕ) := test ((pendientes.drop i).take 850)

theorem comprueba {l : List ℕ} (h : test l=true) : Todos l := by
  exact lista (M:=589824) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h

theorem agrega {i : ℕ} (x : tramo i=true) (y : Todos (pendientes.drop (i+850))) :
    Todos (pendientes.drop i) := by
  intro r hr
  rw [←List.take_append_drop 850 (pendientes.drop i),List.mem_append,List.drop_drop] at hr
  exact hr.elim (comprueba x _) (y _)

private theorem t0 : tramo 0=true := by decide +kernel
private theorem t1 : tramo 850=true := by decide +kernel
private theorem t2 : tramo 1700=true := by decide +kernel
private theorem t3 : tramo 2550=true := by decide +kernel
private theorem t4 : tramo 3400=true := by decide +kernel
private theorem t5 : tramo 4250=true := by decide +kernel
private theorem t6 : tramo 5100=true := by decide +kernel
private theorem t7 : tramo 5950=true := by decide +kernel

theorem bordes : Todos [0,589824] := comprueba (by decide +kernel)

theorem padres : Todos pendientes := by
  change Todos (pendientes.drop 0)
  apply agrega t0
  apply agrega t1
  apply agrega t2
  apply agrega t3
  apply agrega t4
  apply agrega t5
  apply agrega t6
  apply agrega t7
  rw [List.drop_eq_nil_of_le (by rw [QuinceMenos.cuenta])]
  intro _ h
  contradiction

end CodexBFilaDePadres
#print axioms CodexBFilaDePadres.padres
#print axioms CodexBFilaDePadres.bordes
