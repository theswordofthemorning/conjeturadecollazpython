import CodexBPasoPor33279

/- Codex B · Tres rutas que se pueden construir hacia todos
   los destinos de clase cero. La pieza final siempre parte del
   33279. Se conservan las subfamilias normalizadas. -/
namespace CodexBSubfamiliasDelCruce
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBAjusteEnlace
open CodexBNudoCorto CodexBTextoDeUves CodexBFilasDeLectura
open CodexBDosExcepciones
variable {r s t m x y z : ℕ} {L : List Pieza}

set_option maxRecDepth 62000 in
theorem padres : Padre 33279 ∧ Padre 3375 ∧ Padre 159 := by unfold Padre;decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes
def final (t s : ℕ) : List Pieza := [.dos t 33279,.una 33279 s]
def larga (r t s : ℕ) : List Pieza := .dos r 159 :: .dos 159 t :: final t s
def entera (t s : ℕ) : List Pieza := .dos 327679 159 :: larga 159 t s

def Filas (r s : ℕ) (L : List Pieza) := Enlace r s (14*largo L) (total L) (lee L)

theorem ultima (q : Padre s) (j : s%9=0) : Filas 33279 s [.una 33279 s] := by
  have u : CodexBCorteCatorce.Envia 33279 (s%9) := by rw [j];decide +kernel
  have e := (CodexBCorteCatorce.correcta padres.1 q u).enlace
  obtain ⟨a,b,c,d,f⟩ := e
  refine ⟨a,b,c,d,fun n=>?_⟩
  exact (simple _ _ _).mpr (f n)

theorem antepone (p : Padre r) (q : Padre t) (u : Filas t s L) :
    Filas r s (.dos r t :: L) := by
  rw [Filas,largo,paso,mul_add,total,precio]
  exact compone (sale p q) u (fun _ _ _ e f=>⟨_,e,f⟩)

theorem tres (p : Padre t) (q : Padre s) (j : s%9=0) : Filas t s (final t s) :=
  antepone p padres.1 (ultima q j)

theorem siete (p : Padre r) (v : Padre t) (q : Padre s) (j : s%9=0) :
    Filas r s (larga r t s) :=
  antepone p padres.2.2 (antepone padres.2.2 v (tres v q j))

theorem nueve (v : Padre t) (q : Padre s) (j : s%9=0) : Filas 327679 s (entera t s) :=
  antepone CodexBDesde327679.padre padres.2.2 (siete padres.2.2 v q j)

theorem cero (u : Filas r s L) : ∃ x z, lee L x z := by
  obtain ⟨a,_,b,_,g⟩ := u
  exact ⟨_,_,g 0⟩

theorem separa (g : lee (final t s) x z) : ∃ y, Nudo t 33279 x y ∧ Cita 33279 s 14 y z := by
  obtain ⟨y,l,h⟩ := g
  exact ⟨y,l,(simple _ _ _).mp h⟩

theorem peso3 (t s : ℕ) : total (final t s)=peso 16 t+17 := by
  simp only [final,total,precio,h,show CodexBCorteCatorce.tritos 33279=10 by decide +kernel]

theorem peso7 (r t s : ℕ) : total (larga r t s)=peso 16 r+peso 16 t+42 := by
  rw [larga,total,total,peso3,precio,precio,h,h,show peso 16 159=11 by decide +kernel]
  omega

end CodexBSubfamiliasDelCruce
#print axioms CodexBSubfamiliasDelCruce.padres
#print axioms CodexBSubfamiliasDelCruce.tres
#print axioms CodexBSubfamiliasDelCruce.siete
#print axioms CodexBSubfamiliasDelCruce.nueve
#print axioms CodexBSubfamiliasDelCruce.peso3
#print axioms CodexBSubfamiliasDelCruce.peso7
