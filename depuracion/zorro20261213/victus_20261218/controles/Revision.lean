import Ramas
import Cota

/- Comprobaciones adicionales para la revisión del ZIP con el laboratorio en 05ea14b.
   T cuenta una aplicación abreviada. Las listas están en t o q como se indica. -/
namespace Revision
open Salidas QuinceMenos IgualdadIdentitaria

def entrada (r : Nat) := (iterar 16 r + 1) / 3
def compatible (r : Nat) := decide (Reinicios.peso 16 r = 11 ∧
  iterar 16 r + 1 = 3 * entrada r ∧ 27 * entrada r < 25 * r)
def familia := pendientes.filter compatible
def q (r t : Nat) := entrada r + 531441*t

theorem traslado {r t : Nat} (hr : r ∈ familia)
    (hq : q r t % 131072 ∈ Ramas.lista) :
    ∃ m, 0 < m ∧ m < Cota.inicio r t ∧
        iterar 33 (Cota.inicio r t) = iterar 1 m ∧ Identicos (Cota.inicio r t) m := by
  have hc := (List.mem_filter.mp hr).2
  simp only [compatible, decide_eq_true_eq] at hc
  obtain ⟨hw,hx,hlt⟩ := hc
  apply Ramas.comun _ _ hq
  · rw [(Cota.prefijo r t).1]
    unfold Cota.x0 Cota.salto q
    rw [hw]
    omega
  · unfold q Cota.inicio
    omega

set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem cantidad : familia.length = 1570 := by decide +kernel
theorem distintas : Ramas.lista.Nodup := by decide +kernel
theorem inversa : (531441 * 95505) % 131072 = 1 := by decide +kernel

def creciente : Nat → List Nat → Bool
  | _, [] => true
  | k, a::l => decide (k<a) && creciente a l

theorem orden {k : Nat} {l : List Nat} (h : creciente k l = true) :
    l.Nodup ∧ ∀ a ∈ l, k < a := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp only [creciente, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨sin,grande⟩ := ih h.2
    rw [List.nodup_cons]
    refine ⟨⟨fun hx => (Nat.lt_irrefl x) (grande x hx),sin⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|he
    · exact h.1
    · exact Nat.lt_trans h.1 (grande a he)

/-- El árbol enumera primero el resto módulo 36 y luego catorce bits de menor a mayor. -/
def invertir : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => 2^k*(x%2) + invertir k (x/2)

def clave (r : Nat) := (r%36)*16384 + invertir 14 (r/36)

theorem padresDistintos : familia.Nodup := by
  have a : creciente 0 (familia.map clave) = true := by decide +kernel
  have h := (orden a).1
  exact List.Pairwise.of_map (R:=Ne) (S:=Ne) clave (fun _ _ h e => h (congrArg clave e)) h

#print axioms traslado
#print axioms cantidad
#print axioms distintas
#print axioms inversa
#print axioms padresDistintos

def indice (r a : Nat) := 95505 * (a + 131072 - entrada r % 131072) % 131072

theorem modulo (r a v : Nat) (ha : a < 131072) :
    q r (indice r a + 131072*v) % 131072 = a := by
  unfold q indice
  omega

theorem completo {r a : Nat} (hr : r ∈ familia) (ha : a ∈ Ramas.lista) (v : Nat) :
    let t := indice r a + 131072*v
    ∃ m, 0 < m ∧ m < Cota.inicio r t ∧
        iterar 33 (Cota.inicio r t) = iterar 1 m ∧ Identicos (Cota.inicio r t) m := by
  have h := List.all_eq_true.mp Ramas.verifica.2 a ha
  simp only [Ramas.sirve, decide_eq_true_eq] at h
  apply traslado hr
  rw [modulo r a v h.2.1]
  exact ha

theorem inyectiva {r a b : Nat} (ha : a ∈ Ramas.lista) (hb : b ∈ Ramas.lista)
    (he : indice r a = indice r b) : a=b := by
  have u := List.all_eq_true.mp Ramas.verifica.2 a ha
  have v := List.all_eq_true.mp Ramas.verifica.2 b hb
  simp only [Ramas.sirve, decide_eq_true_eq] at u v
  have x := modulo r a 0 u.2.1
  rw [he, modulo r b 0 v.2.1] at x
  exact x.symm

#print axioms modulo
#print axioms completo
#print axioms inyectiva
end Revision
