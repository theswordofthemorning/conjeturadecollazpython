import CodexBFormaDelCruce

/- Codex B · En toda bifurcación de la lectura abierta con una
   pieza antes del brazo de 14 se pasa por el mismo padre.
   El destino está en la clase cero y el otro origen no tiene entrada. -/
namespace CodexBPasoPor33279
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo CodexBCortesPorPadre
open CodexBNudoCorto CodexBCincoPuertas CodexBDosExcepciones
open CodexBCongruenciaDelCruce CodexBTextoDeUves CodexBLecturaUnica CodexBPrevioDeV
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r t s m v w b a z : ℕ} {d : Pieza}

theorem necesario (l : Nudo r s a z) (e : entera (.dos r s)) (q : Cita m s 14 b z)
    (p : Nudo t v w b) : m=33279 ∧ s%9=0 ∧ ¬previo a ∧ opuesto r ∧ encaja t r := by
  have h : v=m := p.2.1.2.symm.trans q.1.2
  subst v
  have f := CodexBPrevioDeV.segunda l e q ⟨.dos t m,w,p⟩
  have u := (CodexBPrevioDeV.tres l.1 f p).1
  rcases CodexBPuertasCompatibles.puertas l q with g|⟨g,i⟩
  · have := CodexBDosLecturas.ordinaria l q g;omega
  have j : s%9=0 := by rw [puerta] at g;split_ifs at g <;> omega
  have k : m=33279 := by rw [V] at u;have := q.1.2;omega
  subst m
  exact ⟨rfl,j,CodexBBifurcacionInversa.sin_previo l.1 f p,CodexBFormaDelCruce.ida p q j l⟩

theorem clasifica (l : Nudo r s a z) (e : entera (.dos r s)) (q : Cita m s 14 b z)
    (p : enlace d w b) :
    ∃ t, d=.dos t 33279 ∧ m=33279 ∧ s%9=0 ∧ ¬previo a ∧ opuesto r ∧ encaja t r := by
  cases d with
  | una t u =>
    have v := (CodexBBifurcacionInversa.separa l e q p).1
    rw [paso] at v;omega
  | dos t u =>
    rw [enlace] at p
    have h : u=m := p.2.1.2.symm.trans q.1.2
    subst u
    have g := necesario l e q p
    exact ⟨t,by rw [g.1],g⟩

theorem existe (p : Nudo t 33279 w b) (q : Cita 33279 s 14 b z) (r : ℕ) :
    (∃ a, Nudo r s a z ∧ entera (.dos r s) ∧ ¬previo a) ↔
      Padre r ∧ opuesto r ∧ encaja t r := by
  have j : s%9=0 := by
    have h := (CodexBIntermedioNecesario.necesario q).2
    rw [show iterar 14 33279=359830 by decide +kernel,CodexBCorteCatorce.marca] at h
    split_ifs at h <;> omega
  rw [←CodexBFormaDelCruce.iff_cruce p q j]
  constructor
  · exact fun ⟨a,g,_⟩=>⟨a,g⟩
  rintro ⟨a,g⟩
  have e : entera (.dos r s) := by
    rw [entera,j]
    exact fun l=>(by decide : ¬CodexBDoceIntermedios.columna 0) l.2
  exact ⟨a,g,e,(necesario g e q p).2.2.1⟩

end CodexBPasoPor33279
#print axioms CodexBPasoPor33279.necesario
#print axioms CodexBPasoPor33279.clasifica
#print axioms CodexBPasoPor33279.existe
