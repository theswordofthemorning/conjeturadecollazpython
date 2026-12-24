import CodexBAvocetasCuantoPesaLaEsperaIndefinida

/- Codex B · R1533 · Avocetas. Una reunión en un rectángulo de fechas siempre contiene una reunión mínima para el orden en ambas fechas. -/
namespace CodexBAvocetasLasEsquinasDeLosDosPlazos
open Salidas (T iterar sumar)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima riesgos fuera)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

def Cita (n d k : ℕ) := ∃x<n,iterar k x=iterar d n
def Dentro (n D K : ℕ) := ∃d≤D,∃k≤K,Cita n d k
def Esquina (n d k : ℕ) :=
  Cita n d k ∧ ∀i≤d,∀j≤k,Cita n i j → i=d ∧ j=k

theorem crece (a : Dentro n d k) (l : d≤D) (u : k≤K) : Dentro n D K := by
  obtain ⟨i,b,j,c,t⟩ := a
  exact ⟨i,b.trans l,j,c.trans u,t⟩

theorem inferior (a : Cita n d k) : ∃i≤d,∃j≤k,Esquina n i j := by
  classical
  have h : ∃s,∃i≤d,∃j≤k,Cita n i j ∧ s=i+j :=
    ⟨_,d,le_rfl,k,le_rfl,a,rfl⟩
  obtain ⟨i,l,j,u,q,e⟩ := Nat.find_spec h
  refine ⟨i,l,j,u,q,?_⟩
  intro x v y w c
  have g : Nat.find h≤x+y := Nat.find_min' h ⟨x,v.trans l,y,w.trans u,c,rfl⟩
  omega

theorem por_esquinas (n D K : ℕ) : Dentro n D K ↔ ∃i≤D,∃j≤K,Esquina n i j := by
  constructor
  · rintro ⟨d,l,k,u,a⟩
    obtain ⟨i,v,j,w,q⟩ := inferior a
    exact ⟨i,v.trans l,j,w.trans u,q⟩
  rintro ⟨i,v,j,w,q⟩
  exact ⟨i,v,j,w,q.1⟩

theorem opuestos (a : Esquina n d k) (t : Esquina n i j) (l : d< i) : j<k := by
  by_contra! h
  exact l.ne (t.2 d l.le k h a.1).1

end CodexBAvocetasLasEsquinasDeLosDosPlazos
#print axioms CodexBAvocetasLasEsquinasDeLosDosPlazos.crece
#print axioms CodexBAvocetasLasEsquinasDeLosDosPlazos.inferior
#print axioms CodexBAvocetasLasEsquinasDeLosDosPlazos.por_esquinas
#print axioms CodexBAvocetasLasEsquinasDeLosDosPlazos.opuestos
