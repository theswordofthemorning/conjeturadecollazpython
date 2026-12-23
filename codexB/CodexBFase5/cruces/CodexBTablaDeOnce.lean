import CodexBOncePasosDeV

/- Codex B · Recuento completo de los sufijos de 11 bits. -/
namespace CodexBTablaDeOnce
open CodexBOncePasosDeV (sirve toma)
set_option maxRecDepth 54000
set_option maxHeartbeats 200000000
set_option Elab.async false

def cantidad (p i : ℕ) := match p with
  | 11 => toma i 6 1 20 1 20
  | 12 => toma i 15 5 35 6 35
  | 13 => toma i 21 11 35 14 35
  | 14 => toma i 18 13 22 16 22
  | 15 => toma i 10 8 10 9 10
  | 16 => toma i 4 2 3 3 3
  | _ => 0

def opciones (p i : ℕ) := (List.range 2048).filter fun q=>decide (sirve p q (3*i+1))

theorem fila11_0 : (opciones 11 0).length=6 := by decide +kernel
theorem fila11_1 : (opciones 11 1).length=1 := by decide +kernel
theorem fila11_3 : (opciones 11 3).length=20 := by decide +kernel
theorem fila11_6 : (opciones 11 6).length=1 := by decide +kernel
theorem fila11_7 : (opciones 11 7).length=20 := by decide +kernel
theorem fila12_0 : (opciones 12 0).length=15 := by decide +kernel
theorem fila12_1 : (opciones 12 1).length=5 := by decide +kernel
theorem fila12_3 : (opciones 12 3).length=35 := by decide +kernel
theorem fila12_6 : (opciones 12 6).length=6 := by decide +kernel
theorem fila12_7 : (opciones 12 7).length=35 := by decide +kernel
theorem fila13_0 : (opciones 13 0).length=21 := by decide +kernel
theorem fila13_1 : (opciones 13 1).length=11 := by decide +kernel
theorem fila13_3 : (opciones 13 3).length=35 := by decide +kernel
theorem fila13_6 : (opciones 13 6).length=14 := by decide +kernel
theorem fila13_7 : (opciones 13 7).length=35 := by decide +kernel
theorem fila14_0 : (opciones 14 0).length=18 := by decide +kernel
theorem fila14_1 : (opciones 14 1).length=13 := by decide +kernel
theorem fila14_3 : (opciones 14 3).length=22 := by decide +kernel
theorem fila14_6 : (opciones 14 6).length=16 := by decide +kernel
theorem fila14_7 : (opciones 14 7).length=22 := by decide +kernel
theorem fila15_0 : (opciones 15 0).length=10 := by decide +kernel
theorem fila15_1 : (opciones 15 1).length=8 := by decide +kernel
theorem fila15_3 : (opciones 15 3).length=10 := by decide +kernel
theorem fila15_6 : (opciones 15 6).length=9 := by decide +kernel
theorem fila15_7 : (opciones 15 7).length=10 := by decide +kernel
theorem fila16_0 : (opciones 16 0).length=4 := by decide +kernel
theorem fila16_1 : (opciones 16 1).length=2 := by decide +kernel
theorem fila16_3 : (opciones 16 3).length=3 := by decide +kernel
theorem fila16_6 : (opciones 16 6).length=3 := by decide +kernel
theorem fila16_7 : (opciones 16 7).length=3 := by decide +kernel
theorem cuenta {p i : ℕ} (l : 11≤p) (u : p≤16) (g : i=0 ∨ i=1 ∨ i=3 ∨ i=6 ∨ i=7) :
    (opciones p i).length=cantidad p i := by
  interval_cases p <;> rcases g with rfl|rfl|rfl|rfl|rfl
  · exact fila11_0
  · exact fila11_1
  · exact fila11_3
  · exact fila11_6
  · exact fila11_7
  · exact fila12_0
  · exact fila12_1
  · exact fila12_3
  · exact fila12_6
  · exact fila12_7
  · exact fila13_0
  · exact fila13_1
  · exact fila13_3
  · exact fila13_6
  · exact fila13_7
  · exact fila14_0
  · exact fila14_1
  · exact fila14_3
  · exact fila14_6
  · exact fila14_7
  · exact fila15_0
  · exact fila15_1
  · exact fila15_3
  · exact fila15_6
  · exact fila15_7
  · exact fila16_0
  · exact fila16_1
  · exact fila16_3
  · exact fila16_6
  · exact fila16_7
end CodexBTablaDeOnce
#print axioms CodexBTablaDeOnce.cuenta
