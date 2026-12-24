import CodexBAvocetasUnCuadradoFinitoParaCadaOrigen

/- Codex B · R1535 · Avocetas. En un diagrama no vacío, conocer el encuentro más temprano en cada reloj y desempatar por el otro fija exactamente el menor cuadrado suficiente. -/
namespace CodexBAvocetasBastanLasDosEsquinasExtremas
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
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)

def Izquierda (n d k : ℕ) :=
  Esquina n d k ∧ ∀i j,Cita n i j → d≤ i
def Derecha (n d k : ℕ) :=
  Esquina n d k ∧ ∀i j,Cita n i j → k≤j

theorem extremos (a : Cita n d k) :
    (∃i j,Izquierda n i j) ∧ (∃u v,Derecha n u v) := by
  classical
  have l : ∃i,∃j,Cita n i j := ⟨d,k,a⟩
  have r : ∃j,∃i,Cita n i j := ⟨k,d,a⟩
  obtain ⟨y,b⟩ := Nat.find_spec l
  obtain ⟨x,c⟩ := Nat.find_spec r
  obtain ⟨i,t,j,_,p⟩ := CodexBAvocetasLasEsquinasDeLosDosPlazos.inferior b
  obtain ⟨u,_,v,q,z⟩ := CodexBAvocetasLasEsquinasDeLosDosPlazos.inferior c
  exact ⟨⟨i,j,p,fun m f s=>t.trans (Nat.find_min' l ⟨f,s⟩)⟩,
    ⟨u,v,z,fun m f s=>q.trans (Nat.find_min' r ⟨m,s⟩)⟩⟩

theorem entre (a : Izquierda n i j) (b : Derecha n u v) (t : Esquina n d k) :
    d≤u ∧ k≤j := by
  have l := a.2 _ _ t.1
  have r := b.2 _ _ t.1
  constructor
  · exact le_of_not_gt fun z=>z.ne (t.2 u z.le v r b.1.1).1
  exact le_of_not_gt fun z=>z.ne (t.2 i l j z.le a.1.1).2

theorem menor (a : Izquierda n i j) (b : Derecha n u v) :
    Termina n H ↔ max u j≤H := by
  constructor
  · intro t
    exact max_le (t _ _ b.1).1 (t _ _ a.1).2
  intro h d k t
  obtain ⟨l,r⟩ := entre a b t
  exact ⟨l.trans ((le_max_left ..).trans h),r.trans ((le_max_right ..).trans h)⟩

end CodexBAvocetasBastanLasDosEsquinasExtremas
#print axioms CodexBAvocetasBastanLasDosEsquinasExtremas.extremos
#print axioms CodexBAvocetasBastanLasDosEsquinasExtremas.entre
#print axioms CodexBAvocetasBastanLasDosEsquinasExtremas.menor
