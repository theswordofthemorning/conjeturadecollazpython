import CodexBCincoNiveles

/- Codex B · Si un destino de la tabla de treinta sufijos tiene
   un vecino menor a 16, el nivel del origen excede la entrada. -/
namespace CodexBLecturaDeLosNiveles
open Salidas (iterar T)
open Reinicios (peso)
open CodexBComprobacionDeCita (inicial)
open CodexBLecturaDeCita (lee)
open CodexBArbolesDeCita (lector)
open CodexBCincoNiveles (nivel previo serie resto especial once huella)
open QuinceMenos (pendientes)
set_option maxRecDepth 54000
set_option maxHeartbeats 200000000
set_option Elab.async false

def impide (z h j g : ℕ) := decide
  (once g=true → z%3^(min 10 (h+2))=huella g%3^(min 10 (h+2)) →
    (z+1)%2^(min j (nivel g+2))≠0)

def excluye (z h j : ℕ) := decide (
  (previo z=true → 5≤h ∧ serie z=false) ∧
  (resto z → 7≤h ∧ ¬especial z) ∧
  (z%729=330 → (List.range 81).all (impide z h j)=true))

def fila (g p j : ℕ) := match lee (lector j) g 12 with
  | none => true
  | some (r,w) => excluye (inicial g j r w) (p-w) j

def revisa (s : ℕ) := (List.range 11).all (fila (iterar 16 s) (peso 16 s))

def tramo (i : ℕ) := ((pendientes.drop i).take 340).all revisa
theorem une {i : ℕ} (x : tramo i=true) (y : (pendientes.drop (i+340)).all revisa=true) :
    (pendientes.drop i).all revisa=true := by
  have t := congrArg (fun l=>List.all l revisa) (List.take_append_drop 340 (pendientes.drop i))
  unfold tramo at x
  rw [List.all_append,List.drop_drop,x,y] at t
  exact t.symm
private theorem caso0 : tramo 0=true := by decide +kernel
private theorem caso1 : tramo 340=true := by decide +kernel
private theorem caso2 : tramo 680=true := by decide +kernel
private theorem caso3 : tramo 1020=true := by decide +kernel
private theorem caso4 : tramo 1360=true := by decide +kernel
private theorem caso5 : tramo 1700=true := by decide +kernel
private theorem caso6 : tramo 2040=true := by decide +kernel
private theorem caso7 : tramo 2380=true := by decide +kernel
private theorem caso8 : tramo 2720=true := by decide +kernel
private theorem caso9 : tramo 3060=true := by decide +kernel
private theorem caso10 : tramo 3400=true := by decide +kernel
private theorem caso11 : tramo 3740=true := by decide +kernel
private theorem caso12 : tramo 4080=true := by decide +kernel
private theorem caso13 : tramo 4420=true := by decide +kernel
private theorem caso14 : tramo 4760=true := by decide +kernel
private theorem caso15 : tramo 5100=true := by decide +kernel
private theorem caso16 : tramo 5440=true := by decide +kernel
private theorem caso17 : tramo 5780=true := by decide +kernel
private theorem caso18 : tramo 6120=true := by decide +kernel
private theorem caso19 : tramo 6460=true := by decide +kernel
private theorem vacio : (pendientes.drop 6800).all revisa=true := by
  rw [List.drop_eq_nil_of_le (by rw [CodexBTachaPadres.padres.1])]
  rfl
theorem todos : pendientes.all revisa=true := by
  have h : (pendientes.drop 0).all revisa=true :=
    une caso0 (une caso1 (une caso2 (une caso3 (une caso4 (
      une caso5 (une caso6 (une caso7 (une caso8 (une caso9 (
      une caso10 (une caso11 (une caso12 (une caso13 (une caso14 (
      une caso15 (une caso16 (une caso17 (une caso18 (une caso19 (
      vacio))))))))))))))))))))
  simpa only [List.drop_zero] using h

end CodexBLecturaDeLosNiveles
#print axioms CodexBLecturaDeLosNiveles.todos
