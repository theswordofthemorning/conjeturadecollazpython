import CodexBMargenDeOnce

/- Codex B · Cuatro causas de descarte. El camino de ida sólo
   comprueba pesos once, la pareja final y dos llegadas. -/
namespace CodexBCuatroDescartes
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBNudoCorto CodexBDosExcepciones
open CodexBTextoDeUves CodexBFilasDeLectura CodexBRedDeOmar CodexBPrevioDeV
open CodexBPrefijoDeOnce
open CodexBPadresDelCruce (Pareja)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r t s x y z a b w n k : ℕ} {L : List Pieza}

def Comparte (x : ℕ) := ∃ a z r m s, Nudo r s a z ∧ Cita m s 14 x z
def Admite (t : ℕ) := ∃ r, Pareja t r
def Final (w : ℕ) := ∃ t b s z, Admite t ∧ Nudo t 33279 w b ∧ Cita 33279 s 14 b z
def Camino (x : ℕ) := ∃ w L, lee L x w ∧ largo L≤4 ∧ Debil L ∧ Final w
def Exceso (w : ℕ) := ∃ y L, lee L y w ∧ largo L≤6 ∧ ¬(largo L≤4 ∧ Debil L)
def Opuesta (a : ℕ) :=
  ∃ z w b r t s, Nudo r s a z ∧ Nudo t 33279 w b ∧ Cita 33279 s 14 b z ∧
    (¬Pareja t r ∨ Exceso w)

def Cae (x : ℕ) := previo x ∨ Comparte x ∨ Camino x ∨ Opuesta x
def Compara (x y : ℕ) := (y<x → Cae x) ∧ (x<y → Cae y)

theorem cero (q : Cita 33279 s 14 b z) : s%9=0 := by
  have h := (CodexBIntermedioNecesario.necesario q).2
  rw [show iterar 14 33279=359830 by decide +kernel,CodexBCorteCatorce.marca] at h
  split_ifs at h <;> omega

theorem contrario (p : Opuesta a) : CodexBCortesPorPadre.opuesto (a%589824) := by
  obtain ⟨z,w,b,r,t,s,h,q,g,_⟩ := p
  rw [h.1.2]
  exact (CodexBFormaDelCruce.ida q g (cero g) h).1

theorem aplica (h : Cae x) : ¬Minima x := by
  rcases h with ⟨d,w,e⟩|⟨a,z,r,m,s,f,q⟩|⟨w,L,u,i,v,t,b,s,z,⟨r,p⟩,g,c⟩|
      ⟨z,w,b,r,t,s,f,g,c,d⟩
  · intro l
    exact (CodexBSufijoDeCinco.orden e).not_ge
      (l w ⟨x,_,_,CodexBRutaAbierta.quieta _,CodexBRutaAbierta.una e⟩)
  · exact CodexBOrdenDelCruce.excluye ((simple (.una _ _) _ _).mpr q)
      ((simple (.dos _ _) _ _).mpr f) (CodexBOrdenDeEntradas.orden f q).1
  · obtain ⟨a,f,_⟩ := CodexBFormaDelCruce.vuelta g c (cero c) p.2.1 p.2.2.1 p.2.2.2.1
    have e := (CodexBMargenDeOnce.compara u (by omega) g c f (cero c)).mpr ⟨p,i,v⟩
    exact CodexBOrdenDelCruce.excluye (CodexBMargenDeOnce.ruta u g c)
      ((simple (.dos _ _) _ _).mpr f) e
  have h0 : ∃ y L, lee L y w ∧ largo L≤6 ∧ ¬(Pareja t r ∧ largo L≤4 ∧ Debil L) := by
    rcases d with d|⟨y,L,q,l,e⟩
    · exact ⟨w,[],rfl,show 0≤6 by decide,fun e=>d e.1⟩
    exact ⟨y,L,q,l,fun a=>e a.2⟩
  obtain ⟨y,L,q,l,e⟩ := h0
  have h1 := (CodexBMargenDeOnce.otro q l g c f (cero c)).mpr e
  exact CodexBOrdenDelCruce.excluye ((simple (.dos _ _) _ _).mpr f)
    (CodexBMargenDeOnce.ruta q g c) h1

end CodexBCuatroDescartes
#print axioms CodexBCuatroDescartes.cero
#print axioms CodexBCuatroDescartes.contrario
#print axioms CodexBCuatroDescartes.aplica
