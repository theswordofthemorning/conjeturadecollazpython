import CodexBAvocetasPreguntas

/- Codex B · R640 · Avocetas. Toda selección finita no vacía de prefijos tendría tramos arbitrariamente largos de cada paridad si hubiera dos clases. -/
namespace CodexBAvocetasParidad
open Finset
open CodexBAvocetasDiferencias CodexBAvocetasEliminacion CodexBAvocetasColumnas
open CodexBAvocetasFranjas CodexBAvocetasPreguntas
open IgualdadIdentitaria (Collatz Identicos)
open scoped Classical

def elige (S : Finset ℕ) (f : Fila) : Tabla :=
  fun j i => if j∈S then f i else false

def impar (S : Finset ℕ) (f : Fila) := decide ((S.filter (fun j=>f j=true)).card % 2 = 1)

noncomputable def bit (S : Finset ℕ) (x a m d i : ℕ) :=
  impar S (fun j=>marca x (numero a m d i j))

variable {S : Finset ℕ} {n p x a m d i : ℕ} {f : Fila}

theorem estable (S : Finset ℕ) (h : Respeta f) : Invariantes (elige S f) := by
  intro j x y e
  unfold elige
  rw [h e]

theorem extremo (t : n∈S) (h : Distingue f) : Distingue (elige S f n) := by
  have eq : elige S f n = f := by funext i; simp [elige,t]
  rwa [eq]

theorem inserta (h : p∉S) (f : Fila) :
    impar (insert p S) f = (f p ^^ impar S f) := by
  unfold impar
  rw [Finset.filter_insert]
  have u : p ∉ S.filter (fun j=>f j=true) := fun e=>h (Finset.mem_filter.mp e).1
  cases g : f p with
  | false => simp
  | true =>
    simp only [ite_true, Finset.card_insert_of_notMem u]
    apply Bool.eq_iff_iff.mpr
    simp
    omega

theorem anade (h : p∉S) (f : Fila) :
    elige (insert p S) f = suma (sola p f) (elige S f) := by
  funext j i
  by_cases e : j=p
  · subst j; simp [elige,suma,sola,h]
  simp [elige,suma,sola,e]

theorem cuenta (h : ∀ j∈S, j≤n) (f : Fila) (a m d i : ℕ) :
    lee n (lectura a m (elige S f)) (2^d) i =
    impar S (fun j=>f (numero a m d i j)) := by
  induction S using Finset.induction_on with
  | empty =>
    have t : lectura a m (elige ∅ f)=fun _ _=>false := by funext j z; simp [lectura,elige]
    simp [t,vacia,impar]
  | @insert p S g ih =>
    rw [anade g,suma_leida, elegido (h p (by simp)),
        ih (fun j t=>h j (by simp [t])),inserta g]

theorem ambos (g : ¬Collatz) (u : 0<x) (p : 0<m) (h : S.Nonempty)
    (a L : ℕ) (b : Bool) : ∃ H, ∀ d≥H, ∃ j, 0<j ∧ j+L<2^d ∧
      ∀ i≤L, bit S x a m d (j+i)=b := by
  have e := extremo (S.max'_mem h) (separa g u)
  obtain ⟨H,t⟩ := tramos (estable S (conserva x)) e p b a L
  refine ⟨H,fun d w=>?_⟩
  obtain ⟨j,l,v,c⟩ := t d w
  refine ⟨j,l,v,fun i z=>?_⟩
  exact (cuenta (fun j k=>S.le_max' j k) (marca x) a m d (j+i)).symm.trans (c i z)

theorem todos (g : Collatz) (u : 0<x) (p : 0<m) (v : 0 < i) (S : Finset ℕ) (a d : ℕ) :
    bit S x a m d i = decide (S.card%2=1) := by
  have eq : S.filter (fun j=>marca x (numero a m d i j)=true)=S := by
    apply Finset.filter_true_of_mem
    intro j _
    apply (si ..).mpr
    apply CodexBUnSoloColorQueSeProlongue.todos g u
    unfold numero CodexBTodasLasClasesEnCadaLinea.linea
    positivity
  unfold bit impar
  rw [eq]

theorem criterio (u : 0<x) (p : 0<m) (h : S.Nonempty) (a L : ℕ) :
    Collatz ↔ ∀ H, ∃ d≥H, ∀ j, 0<j → j+L<2^d →
      ∃ i≤L, bit S x a m d (j+i) = decide (S.card%2=1) := by
  constructor
  · exact fun g H=>⟨H,le_rfl,fun j e _=>⟨0,Nat.zero_le _,todos g u p (by omega) S a H⟩⟩
  intro r
  by_contra g
  obtain ⟨H,t⟩ := ambos g u p h a L (!decide (S.card%2=1))
  obtain ⟨d,v,k⟩ := r H
  obtain ⟨j,o,l,w⟩ := t d v
  obtain ⟨i,z,b⟩ := k j o l
  have e := b.symm.trans (w i z)
  cases r' : decide (S.card%2=1) <;> rw [r'] at e <;> contradiction

end CodexBAvocetasParidad
#print axioms CodexBAvocetasParidad.estable
#print axioms CodexBAvocetasParidad.extremo
#print axioms CodexBAvocetasParidad.inserta
#print axioms CodexBAvocetasParidad.anade
#print axioms CodexBAvocetasParidad.cuenta
#print axioms CodexBAvocetasParidad.ambos
#print axioms CodexBAvocetasParidad.todos
#print axioms CodexBAvocetasParidad.criterio
