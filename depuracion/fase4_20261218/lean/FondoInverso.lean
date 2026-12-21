import OrdenInverso

/- La tabla de cada fecha después de 68 tiene una fila por precisión.
   Se puede consultar fuera de la tabla sin cambiar la función. -/
namespace AlturaInversa
open Salidas Reinicios Letras EnlacePar

def filas {α : Type} (n : ℕ) (f : ℕ → α) (r : ℕ) : α :=
  ((List.range n).map f).getD r (f r)

theorem filas_eq {α : Type} (n : ℕ) (f : ℕ → α) (r : ℕ) : filas n f r=f r := by
  by_cases h : r < n
  · have a : r < ((List.range n).map f).length := by simpa using h
    simp [filas,List.getD,List.getElem?_eq_getElem a]
  · have a : ((List.range n).map f).length ≤ r := by simp;omega
    simp [filas,List.getD,List.getElem?_eq_none a]

def tabla (g : Estado → Letras.Vector) (c : Estado) : Letras.Vector :=
  filas (K+1) (fun n => filas (3^n) (fun r => g ⟨n,r⟩)) c.n c.r

theorem tabla_eq (g : Estado → Letras.Vector) (c : Estado) : tabla g c=g c := by
  rw [tabla,filas_eq,filas_eq]

def pesoFinal : ℕ → Estado → Letras.Vector
  | 0 => fun c => cortaPeso (minimo 389 c) final
  | n+1 => tabla (fun c => devuelve (388-n) c
      (pesoFinal n (cambio (388-n) c false)) (pesoFinal n (cambio (388-n) c true)))

theorem ultimas {n i : ℕ} (hn : n≤321) (h : i≠1) (c : Estado) :
    codifica n i c (pesoFinal n c) := by
  induction n generalizing i c with
  | zero => exact fin_cuenta h c
  | succ n ih =>
    rw [pesoFinal,tabla_eq]
    have e (b : Bool) : destino (388-n) i b = 0 := by
      rw [destino,ite_eq_right (by omega)]
    apply rama (by omega) <;> rw [e] <;> exact ih (by omega) (by decide) _

#print axioms tabla_eq
#print axioms ultimas
end AlturaInversa
