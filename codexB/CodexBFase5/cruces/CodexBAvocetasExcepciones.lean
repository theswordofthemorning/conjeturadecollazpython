import CodexBAvocetasParejas

/- Codex B · R642 · Avocetas. Dos parejas pueden tener excepciones. Basta que coincidan sus dos indicadores en una columna por tramo. -/
namespace CodexBAvocetasExcepciones
open Finset
open CodexBAvocetasPreguntas CodexBAvocetasParidad
open IgualdadIdentitaria (Identicos Collatz)
open CodexBAvocetasDiferencias (nula_iff)

noncomputable def excepcion (x u v : ℕ) := marca x u ^^ marca x v

def Coinciden (p q r s x a m d i : ℕ) :=
  excepcion x (numero a m d i p) (numero a m d i q) =
  excepcion x (numero a m d i r) (numero a m d i s)

def Repeticion (p q r s x a m L : ℕ) :=
  ∀ H, ∃ d≥H, ∀ j, 0<j → j+L<2^d → ∃ i≤L, Coinciden p q r s x a m d (j+i)

variable {p q r s x a m L : ℕ}

theorem significado (x u v : ℕ) : excepcion x u v=false ↔ (Identicos x u ↔ Identicos x v) := by
  rw [excepcion,nula_iff,Bool.eq_iff_iff,si,si]

theorem cuatro (h : p<q) (k : q<r) (t : r<s) (x a m d i : ℕ) :
    Coinciden p q r s x a m d i ↔ bit {p,q,r,s} x a m d i=false := by
  unfold Coinciden excepcion bit
  rw [inserta (show p∉({q,r,s} : Finset ℕ) by simp;omega),
      inserta (show q∉({r,s} : Finset ℕ) by simp;omega),
      inserta (show r∉({s} : Finset ℕ) by simp;omega)]
  have u (f : ℕ → Bool) : impar {s} f = f s := by
    rw [show ({s} : Finset ℕ) = insert s ∅ from rfl, inserta (by simp)]
    simp [impar]
  rw [u,←Bool.xor_assoc,nula_iff]

theorem ambos_tramos (g : ¬Collatz) (h : p<q) (k : q<r) (t : r<s) (u : 0<x)
    (z : 0<m) (a L : ℕ) (b : Bool) : ∃ H, ∀ d≥H, ∃ j, 0<j ∧ j+L<2^d ∧
      ∀ i≤L, (Coinciden p q r s x a m d (j+i) ↔ b=false) := by
  obtain ⟨H,o⟩ := ambos g u z (S:={p,q,r,s}) (by simp) a L b
  refine ⟨H,fun d w=>?_⟩
  obtain ⟨j,v,c,e⟩ := o d w
  refine ⟨j,v,c,fun i l=>?_⟩
  rw [cuatro h k t,e i l]

theorem repeticion (h : p<q) (k : q<r) (t : r<s) (u : 0<x) (z : 0<m) (a L : ℕ) :
    Collatz ↔ Repeticion p q r s x a m L := by
  have c : ({p,q,r,s} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem (show p∉({q,r,s} : Finset ℕ) by simp;omega),
      card_insert_of_notMem (show q∉({r,s} : Finset ℕ) by simp;omega),
      card_insert_of_notMem (show r∉({s} : Finset ℕ) by simp;omega),card_singleton]
  rw [criterio u z (S:={p,q,r,s}) (by simp) a L]
  simp only [Repeticion,cuatro h k t,c]
  rfl

theorem fila_de_las_V (L : ℕ) :
    Collatz ↔ Repeticion 0 1 2 3 1 8 18 L :=
  repeticion (by decide) (by decide) (by decide) (by decide) (by decide) _ _

theorem padre (b h c r L : ℕ) :
    Collatz ↔ Repeticion 0 1 2 3 1 (r+589824*c) (589824*2^b*3^h) L :=
  repeticion (by decide) (by decide) (by decide) (by decide) (by positivity) _ _

end CodexBAvocetasExcepciones
#print axioms CodexBAvocetasExcepciones.significado
#print axioms CodexBAvocetasExcepciones.cuatro
#print axioms CodexBAvocetasExcepciones.ambos_tramos
#print axioms CodexBAvocetasExcepciones.repeticion
#print axioms CodexBAvocetasExcepciones.fila_de_las_V
#print axioms CodexBAvocetasExcepciones.padre
