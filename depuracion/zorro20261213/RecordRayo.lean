/- Coincidencia de los primeros cruces en la sucesión de precios
   del emparejamiento y en la órbita ordinaria. -/
import RecordFuente
namespace RecordRayo
open Salidas TechoTerminal MinimosTecho FuenteTerminal PrimeraMarca
open EmparejarFuente EmparejarTecho RayoFuente RecordFuente
variable {M n k i : Nat} {f : Nat → Nat}

def Cruzar (M : Nat) (f : Nat → Nat) (n : Nat) :=
  M<24*n+17 ∧ ∃ i, Fuente n (f i) ∧ ∀ j, j<i → Activa M (f j) (f (j+1))

theorem recorrer (h : ∀ j, j<i → Activa M (f j) (f (j+1))) :
    Ruta M i (f 0) (f i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have t := ih (fun j a => h j (by omega))
    exact EmparejarTecho.sumar t (show Ruta M 1 (f i) (f (i+1)) from
      ⟨_,h i (by omega),rfl⟩)

theorem antes (h : Rayo f) (a : Ruta M i (f 0) (f i)) :
    ∀ j, j<i → Activa M (f j) (f (j+1)) := by
  induction i with
  | zero => intro j b; omega
  | succ i ih =>
    obtain ⟨z,t,u⟩ := ultima a
    have eq := fija (pasos t) (tramo h i)
    rw [eq] at t u
    intro j b
    by_cases e : j=i
    · rwa [e]
    exact ih t j (by omega)

theorem equivalencia (h : Rayo f) (b : f 0≤M) :
    Cruzar M f n ↔ Primera M (f 0) n := by
  have p := (extremos (h.1 0)).1
  constructor
  · rintro ⟨g,i,d,t⟩
    exact ((exacta p b).mp ⟨g,i,_,recorrer t,d⟩).1
  intro a
  have c : ¬Circuito M (f 0) := by
    rintro ⟨j,t⟩
    exact abierto h ⟨j,pasos t⟩
  obtain ⟨g,i,s,t,d⟩ := (exacta p b).mpr ⟨a,c⟩
  have eq := fija (pasos t) (tramo h i)
  rw [eq] at t d
  exact ⟨g,i,d,antes h t⟩

theorem existe (h : Rayo f) (b : f 0≤M) :
    ∃ n, Cruzar M f n ∧ Primera M (f 0) n := by
  obtain ⟨i,t⟩ := EscapeFuente.finitos h.2 M
  have u : ¬Activa M (f i) (f (i+1)) := fun a =>
    Nat.not_le.mpr (t i (Nat.le_refl _)) (limites (red a)).2.1
  obtain ⟨j,a,d⟩ := OctavaDoble.primero (P:=fun k => ¬Activa M (f k) (f (k+1))) u
  obtain ⟨n,p,w⟩ := h.1 j
  have v : Cruzar M f n := ⟨Nat.lt_of_not_ge fun e => a ⟨n,p,w,e⟩,j,p,
    fun l e => Classical.byContradiction (d l e)⟩
  exact ⟨n,v,(equivalencia h b).mp v⟩

end RecordRayo
#print axioms RecordRayo.antes
#print axioms RecordRayo.equivalencia
#print axioms RecordRayo.existe
