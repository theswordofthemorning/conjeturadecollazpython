/- Cortes con el mismo peso. Un valor común sólo puede recibir
   orígenes de un intervalo corto. Un tramo de impares permite
   cruzar el techo sin que se adelante la primera marca. -/
import MinimosPequenos
namespace MarcaAscendente
open Salidas PalabrasExcursion DosParesFinales PrimeraMarca
open MinimosTecho TechoTerminal
variable {k r a b x y z M i n j v : Nat}

theorem estrecho (p : Firme k x) (w : cuenta k x=cuenta k y)
    (s : iterar k x=iterar k y) : y≤x+k := by
  have g := correccion p
  rw [s,w] at g
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (CapasPrefijos.multiplicador k y) g)
    (Nat.pow_pos (by decide))

theorem bajoFin (u : i≤k)
    (b : 2^k*3^(cuenta i x)≤2^i*3^(cuenta k x)) : iterar i x≤iterar k x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [ContraccionParidades.suma,Nat.pow_add,Nat.pow_add 3] at b
  have t : 2^l≤3^(cuenta l (iterar i x)) := by
    rw [Nat.mul_assoc] at b
    have u := Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by decide))
    rw [Nat.mul_comm (2^l)] at u
    exact Nat.le_of_mul_le_mul_left u (Nat.pow_pos (by decide))
  rw [sumar]
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right _ t) (CapasPrefijos.multiplicador l (iterar i x)))
    (Nat.pow_pos (by decide))

theorem distingue (p : ∀ i, i<k → iterar i x≤M)
    (s : ∀ i, k≤i → i<k+r → iterar i x%2=1)
    (v : iterar (k+r) x=36*n+26) (g : 3*M+1<2*iterar (k+r) x) :
    Primera M x n := by
  refine ⟨k+r,formas.mpr ⟨by omega,Or.inl v⟩,?_⟩
  intro i u
  by_cases t : i<k
  · exact bajo (p i t)
  exact impar (s i (by omega) u)

theorem comparte (p : Primera M x n) (g : 0<x) (b : x≤M) :
    ∃ a, Minimo M a ∧ a≤x ∧ Primera M a n := by
  obtain ⟨a,r,t⟩ := DetectorTecho.minimo p (.base g b)
  exact ⟨a,t,t.2.2 x (.vuelta r),(PrimeraMarca.conserva r).mp p⟩

theorem baja (q : EsperaMarcas.Fecha M a n v) (p : Evento M (iterar i x) n)
    (t : iterar (i+2+j) x<a) : iterar (v+2+j) a<a := by
  have u : iterar (v+2) a=iterar (i+2) x := by
    rw [sumar v 2,sumar i 2]
    exact q.1.2.trans p.2.symm
  rw [sumar,u,← sumar]
  exact t

end MarcaAscendente
#print axioms MarcaAscendente.estrecho
#print axioms MarcaAscendente.bajoFin
#print axioms MarcaAscendente.distingue
#print axioms MarcaAscendente.comparte
#print axioms MarcaAscendente.baja
