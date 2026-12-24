import CodexBAvocetasAntesDeLaVuelta

/- Codex B · R667 · Avocetas. Para paso tres módulo ocho no hay encuentro local en cuatro pasos. Los dos extremos quedan por debajo de las visitas anteriores salvo en el borde tres. -/
namespace CodexBAvocetasLaParejaQueFalla
open Salidas (T iterar)
open CodexBAvocetasCopias (Visita puntas)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar
set_option maxHeartbeats 1000000

def A (t : ℕ) := 7+16*t
def B (t : ℕ) := 10+24*t

theorem ladoA (t : ℕ) :
    iterar 4 (A t)=13+27*t ∧ (∀ j≤4, A t≤ iterar j (A t)) := by
  have p : T (A t)=11+24*t := by unfold A T;split <;> omega
  have q : T (11+24*t)=17+36*t := by unfold T;split <;> omega
  have r : T (17+36*t)=26+54*t := by unfold T;split <;> omega
  have s : T (26+54*t)=13+27*t := by unfold T;split <;> omega
  constructor
  · simp only [iterar,p,q,r,s]
  intro j l
  interval_cases j <;> simp only [iterar,p,q,r,s] <;> unfold A <;> omega

theorem ladoB (t : ℕ) :
    iterar 4 (B t)<A t ∧ (∀ j≤4, iterar j (B t)≤B t) := by
  have p : T (B t)=5+12*t := by unfold B T;split <;> omega
  have q : T (5+12*t)=8+18*t := by unfold T;split <;> omega
  have r : T (8+18*t)=4+9*t := by unfold T;split <;> omega
  have s : T (4+9*t)<A t := by unfold A T;split <;> omega
  constructor
  · simpa only [iterar,p,q,r] using s
  intro j l
  unfold A at s
  interval_cases j <;> simp only [iterar,p,q,r] <;> unfold B <;> omega

theorem fuera (t : ℕ) : ¬Cita 4 (A t) (B t) := by
  rw [puntas]
  rintro (⟨j,l,e⟩|⟨j,l,e⟩)
  · exact (ladoB t).1.not_ge (((ladoA t).2 j l).trans e.le)
  have h := (ladoB t).2 j l
  rw [e,(ladoA t).1] at h
  unfold B at h
  omega

theorem mala {v : ℕ} (g : v%8=3) (u : 3<v) :
    ¬Cita 4 (1+2*v) (1+3*v) ∧
    iterar 4 (1+2*v)<1+4*v ∧ iterar 4 (1+3*v)<1+2*v := by
  have a : 1+2*v=A (v/8) := by unfold A;omega
  have b : 1+3*v=B (v/8) := by unfold B;omega
  rw [a,b]
  exact ⟨fuera _,by rw [(ladoA _).1];omega,(ladoB _).1⟩

end CodexBAvocetasLaParejaQueFalla
#print axioms CodexBAvocetasLaParejaQueFalla.ladoA
#print axioms CodexBAvocetasLaParejaQueFalla.ladoB
#print axioms CodexBAvocetasLaParejaQueFalla.fuera
#print axioms CodexBAvocetasLaParejaQueFalla.mala
