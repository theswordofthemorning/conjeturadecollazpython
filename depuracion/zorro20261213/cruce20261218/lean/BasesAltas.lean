import Lean
import Cota

/-!
  Ratón y Leonas. Bloques de ocho para el primer intervalo de 128 periodos.
  Dos campos de trece bits por resto. El núcleo comprueba la tabla completa.
-/
namespace BasesAltas
open Salidas Reinicios QuinceMenos IgualdadIdentitaria BasesPadres Cota
set_option maxRecDepth 90000
set_option maxHeartbeats 0

def celdas : Nat → Nat
  | 0 => 0
  | j+1 => (celdas j <<< 26) + (3^peso 8 (255-j) * 8192 + iterar 8 (255-j))

def bloque (r : Nat) := (celdas 256 >>> (26*r)) % 67108864

def ocho (x : Nat) := (bloque (x%256) % 8192) + (bloque (x%256)/8192)*(x/256)

def test : Nat → Nat → Nat → Bool
  | 0, n, y => y < n
  | h+1, n, y => if y<n then true else test h n (ocho y)

def comprueba (r t : Nat) := test 45 (inicio r t) (x0 r + salto r*t)
def fila (r : Nat) := (List.range 128).all (comprueba r)

theorem tabla_ocho : (List.range 256).all (fun r =>
    decide (bloque r % 8192 = iterar 8 r ∧ bloque r/8192 = 3^peso 8 r)) = true := by
  decide +kernel

theorem valor (x : Nat) : ocho x = iterar 8 x := by
  have h := of_decide_eq_true (List.all_eq_true.mp tabla_ocho (x%256)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  have l := (alzar 8 (x%256) (x/256)).1
  unfold ocho
  rw [h.1,h.2]
  rw [show 2^8=256 by decide, Nat.mod_add_div] at l
  exact l.symm

theorem test_correcto (h r x : Nat) (a : test h r x = true) :
    ∃ i, i ≤ h ∧ iterar (8*i) x < r := by
  induction h generalizing x with
  | zero =>
    simp [test] at a
    exact ⟨0, by decide, a⟩
  | succ h ih =>
    rw [test] at a
    split at a
    · exact ⟨0, Nat.zero_le _, by simpa [iterar]⟩
    · obtain ⟨i,hi,d⟩ := ih (ocho x) a
      rw [valor] at d
      refine ⟨i+1, by omega, ?_⟩
      rw [show 8*(i+1)=8+8*i by omega, sumar]
      exact d

theorem unir {l q : List Nat} (h : l.all fila = true) (e : q.all fila = true) :
    (l ++ q).all fila = true := by rw [List.all_append,h,e]; rfl

/- Los bloques sirven para limitar la memoria del núcleo. La concatenación
   se coteja con QuinceMenos.pendientes dentro de la prueba. -/
open Lean Elab Command in
run_cmd
  let resto := QuinceMenos.pendientes
  let tam := 48
  let mut todos ← `(([] : List Nat))
  let mut prueba ← `((rfl : ([] : List Nat).all fila = true))
  let cantidad := (resto.length + tam - 1) / tam
  for paso in [:cantidad] do
    let i := cantidad - 1 - paso
    let datos := (((resto.drop (i*tam)).take tam).map fun r => Syntax.mkNumLit (toString r)).toArray
    let ls := mkIdent (.mkSimple s!"grupo_{i}")
    let ok := mkIdent (.mkSimple s!"valido_{i}")
    elabCommand (← `(def $ls : List Nat := [$[$datos:num],*]))
    elabCommand (← `(theorem $ok : List.all $ls fila = true := by decide +kernel))
    todos ← `($ls ++ $todos)
    prueba ← `(unir $ok $prueba)
  let todo := mkIdent `total
  elabCommand (← `(theorem $todo : QuinceMenos.pendientes.all fila = true := by
    have eq : QuinceMenos.pendientes = $todos := by decide +kernel
    rw [eq]
    exact $prueba))

#print axioms total

theorem verifica {r t : Nat} (hr : r ∈ QuinceMenos.pendientes) (ht : t < 128) :
    ∃ j, j ≤ 45 ∧ iterar (16+8*j) (inicio r t) < inicio r t := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp total r hr) t (List.mem_range.mpr ht)
  obtain ⟨j,hj,d⟩ := test_correcto _ _ _ h
  refine ⟨j,hj,?_⟩
  rw [sumar,(prefijo r t).1]
  exact d

#print axioms tabla_ocho
#print axioms valor
#print axioms verifica
end BasesAltas
