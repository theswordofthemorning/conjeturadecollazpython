import CodexBPrimeraDeFila

/- Codex B · Dos pruebas con constantes explícitas. En ambos casos
   las dos ramas a la entrada de la V llevan representantes de
   la lista de QuinceMenos. -/
namespace CodexBDosFilas
open Salidas Reinicios IgualdadIdentitaria CodexBVertice
open CodexBFilaInfinita CodexBCincoDescartes
attribute [local irreducible] T peso iterar camino QuinceMenos.pendientes
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

theorem miembros : 27∈QuinceMenos.pendientes ∧ 91∈QuinceMenos.pendientes ∧
    6055∈QuinceMenos.pendientes := by decide +kernel

section
open CodexBFilaDePadres

theorem datos370 : 0<t₀ ∧ t₀<2^370 ∧ z₀%3=2 := by decide +kernel

theorem padres370 (n r : ℕ) (h : r∈QuinceMenos.pendientes) :
    camino 587 (origen 370 t₀ n r)=2*destino z₀ 202 n ∧
    EsV (2*destino z₀ 202 n) ∧
    2*destino z₀ 202 n<9*(t₀+2^370*n) ∧
    Descarta (origen 370 t₀ n r) (9*(t₀+2^370*n)) := by
  have a : Base 370 t₀ z₀ 202 r := padres r h
  have b : Base 370 t₀ z₀ 202 0 := bordes _ (by simp)
  obtain ⟨e,f⟩ := uve a datos370.2.2 n
  exact ⟨e,f,ya_bajo (by decide +kernel) (by decide +kernel) _,
    excluye a b datos370.1 n⟩

theorem primera370 : Primera 370 t₀ 202 27 91 := by
  apply primera (k:=370) (t:=t₀) (w:=202) (r:=27) (s:=91) (z:=z₀) (padres _ miembros.1) (padres _ miembros.2.1)
    (by decide) datos370.2.2
  · decide +kernel
  · decide +kernel
end

section
open CodexBFilaSinHuecos

theorem datos444 : 0<t₀ ∧ t₀<2^444 ∧ z₀%3=2 := by decide +kernel

theorem todos444 (n r : ℕ) (h : r≤589824) :
    camino 689 (origen 444 t₀ n r)=2*destino z₀ 230 n ∧
    EsV (2*destino z₀ 230 n) ∧
    2*destino z₀ 230 n<9*(t₀+2^444*n) ∧
    Descarta (origen 444 t₀ n r) (9*(t₀+2^444*n)) := by
  have a : Base 444 t₀ z₀ 230 r := fila h
  have b : Base 444 t₀ z₀ 230 0 := fila (by decide)
  obtain ⟨e,f⟩ := uve a datos444.2.2 n
  exact ⟨e,f,ya_bajo (by decide +kernel) (by decide +kernel) _,
    excluye a b datos444.1 n⟩

theorem primera444 : Primera 444 t₀ 230 27 6055 := by
  apply primera (k:=444) (t:=t₀) (w:=230) (r:=27) (s:=6055) (z:=z₀) (fila (by decide)) (fila (by decide)) (by decide) datos444.2.2
  · decide +kernel
  · decide +kernel

end
end CodexBDosFilas
#print axioms CodexBDosFilas.miembros
#print axioms CodexBDosFilas.padres370
#print axioms CodexBDosFilas.primera370
#print axioms CodexBDosFilas.todos444
#print axioms CodexBDosFilas.primera444
