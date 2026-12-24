import CodexBAvocetasTramo

/- Codex B · R652 · Avocetas. La prueba de un tablero completo a plazo fijado es un algoritmo finito. Se admiten huecos de longitud acotada. -/
namespace CodexBAvocetasDecision
open Salidas (iterar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado
open CodexBAvocetasParejas (Empareja)
open CodexBIdentidad (shortcut)
open CodexBPendientesImpares (Cita)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar

def acierta (q : ℕ) (v : Cuatro) :=
  (List.range 3).any fun k => toca q (v 0) (v (k+1)) &&
    toca q (v (izq k)) (v (der k))

def tablero (a m L d q : ℕ) :=
  (List.range (2^d)).all fun j => decide (j=0 ∨ 2^d≤j+L) ||
    (List.range (L+1)).any fun i => acierta q (numero a m d (j+i))

def Cubre (a m L d q : ℕ) :=
  ∀ j, 0<j → j+L<2^d → ∃ i≤L, ∃ k<3, Juntas k q (numero a m d (j+i))

variable {a m L d q k x y : ℕ} {v : Cuatro}

theorem lectura (q : ℕ) (v : Cuatro) : acierta q v=true ↔ ∃ k<3, Juntas k q v := by
  simp only [acierta,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    CodexBAvocetasCertificado.lectura,Juntas]

theorem exacto (a m L d q : ℕ) : tablero a m L d q=true ↔ Cubre a m L d q := by
  simp only [Cubre,tablero,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq,
    List.any_eq_true,lectura,Nat.lt_succ_iff]
  constructor
  · intro g j p u
    exact (g j (by omega)).resolve_left (by omega)
  intro f j _
  by_cases u : j=0 ∨ 2^d≤j+L
  · exact Or.inl u
  exact Or.inr (f j (by omega) (by omega))

theorem encuentro (h : Cita q x y) : Identicos x y := by
  obtain ⟨i,_,j,_,e⟩ := h
  exact (shortcut ..).mpr ⟨i,j,e⟩

theorem partida (r : k<3) (t : Juntas k q v) :
    Empareja v {0,1,2,3} := by
  have g : Empareja v {0,k+1,izq k,der k} := by
    have b : ∀ j<3, 0∉({izq j,der j} : Finset ℕ) ∧ j+1∉({izq j,der j} : Finset ℕ) := by decide +kernel
    apply Empareja.par (S:={izq k,der k}) (by omega) (b k r).1 (b k r).2 (encuentro t.1)
    · exact .par (S:=∅) (by unfold izq der; split_ifs <;> omega)
        (by simp) (by simp) (encuentro t.2) .vacia
  have e : ∀ j<3, ({0,j+1,izq j,der j} : Finset ℕ)={0,1,2,3} := by decide +kernel
  rwa [e _ r] at g

end CodexBAvocetasDecision
#print axioms CodexBAvocetasDecision.lectura
#print axioms CodexBAvocetasDecision.exacto
#print axioms CodexBAvocetasDecision.encuentro
#print axioms CodexBAvocetasDecision.partida
