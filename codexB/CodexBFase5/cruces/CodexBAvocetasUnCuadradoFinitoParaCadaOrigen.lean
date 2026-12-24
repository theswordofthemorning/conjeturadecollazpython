import CodexBAvocetasLasEsquinasDeLosDosPlazos

/- Codex B · R1534 · Avocetas. Para cada origen, incluso en una clase que se fugue, las reuniones mínimas quedan en un cuadrado finito que puede depender del origen. -/
namespace CodexBAvocetasUnCuadradoFinitoParaCadaOrigen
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
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas opuestos)

def Termina (n H : ℕ) := ∀d k,Esquina n d k → d≤H ∧ k≤H

theorem hay (n : ℕ) : ∃H,Termina n H := by
  classical
  by_cases h : ∃d,∃k,Cita n d k
  · obtain ⟨K,a⟩ := Nat.find_spec h
    have v : ∃k,∃d,Cita n d k := ⟨K,_,a⟩
    obtain ⟨D,b⟩ := Nat.find_spec v
    refine ⟨max D K,fun d k t=>?_⟩
    have u : Nat.find h≤d := Nat.find_min' h ⟨k,t.1⟩
    have l : Nat.find v≤k := Nat.find_min' v ⟨d,t.1⟩
    constructor
    · by_contra! r
      exact (lt_of_le_of_lt (le_max_left ..) r).ne (t.2 D (by omega) _ l b).1
    by_contra! r
    exact (lt_of_le_of_lt (le_max_right ..) r).ne (t.2 _ u K (by omega) a).2
  exact ⟨0,fun d k t=>False.elim (h ⟨d,k,t.1⟩)⟩

theorem sigue (a : Termina n H) (l : H≤K) : Termina n K :=
  fun d k t=>⟨(a d k t).1.trans l,(a d k t).2.trans l⟩

theorem exacto : Termina n H ↔ ∀d k,Dentro n d k ↔ Dentro n (min d H) (min k H) := by
  constructor
  · intro t d k
    refine ⟨fun v=>?_,fun a=>crece a (min_le_left ..) (min_le_left ..)⟩
    obtain ⟨i,a,j,b,c⟩ := (por_esquinas ..).mp v
    exact ⟨i,le_min a (t i j c).1,j,le_min b (t i j c).2,c.1⟩
  intro t d k a
  obtain ⟨i,v,j,l,u⟩ := (t d k).mp ⟨d,le_rfl,k,le_rfl,a.1⟩
  obtain ⟨rfl,rfl⟩ := a.2 i (le_min_iff.mp v).1 j (le_min_iff.mp l).1 u
  exact ⟨(le_min_iff.mp v).2,(le_min_iff.mp l).2⟩

end CodexBAvocetasUnCuadradoFinitoParaCadaOrigen
#print axioms CodexBAvocetasUnCuadradoFinitoParaCadaOrigen.hay
#print axioms CodexBAvocetasUnCuadradoFinitoParaCadaOrigen.sigue
#print axioms CodexBAvocetasUnCuadradoFinitoParaCadaOrigen.exacto
