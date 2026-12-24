import CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad

/- Codex B · R1499 · Avocetas. Dentro de cada progresión de paso positivo hay otra en la que un origen menor alcanza el primer paso, sin acotar el reloj de ese origen. -/
namespace CodexBAvocetasUnaSubprogresionEnteraPierde
open Salidas (T iterar sumar)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo anterior)
open CodexBAvocetasDosListasParaElMismoDestino (conPlazo libres con sin menos)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasElCosteDeRetirarElPlazo (factor densidad superan)
open CodexBAvocetasInfinitosGanadoresAunSinPlazo (sin_techo)
open CodexBPasoTernario (ajusta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso (socio)
open CodexBAvocetasPrepararUnaProgresionDeRivales (separa fija unidad)
open CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad (ajustada)

def Huecos (F : ℕ → Prop) :=
  ∀A>0,∀B,∃C>0,∃D,∀j,¬F (A*(C*j+D)+B)

theorem rivales (p : 0<A) (B : ℕ) :
    ∃C>0,∃D,∀j,∃x<A*(C*j+D)+B,∃k,iterar k x=T (A*(C*j+D)+B) := by
  obtain ⟨s,b,q,t⟩ := ajustada p B
  refine ⟨3^(2*(s+2)),by positivity,b,fun j=>?_⟩
  obtain ⟨z,e⟩ := t j
  exact socio (by positivity) e

theorem huecos (p : 0<d) : Huecos (Solo d) := by
  intro A l B
  obtain ⟨C,r,D,t⟩ := rivales l B
  refine ⟨C,r,D,fun j v=>?_⟩
  obtain ⟨x,b,k,e⟩ := t j
  exact anterior v p x b k (by rw [iterar,iterar,e])

theorem pierde (p : 0<d) (l : 0<A) (B : ℕ) : ∃j,¬Solo d (A*j+B) := by
  obtain ⟨C,_,D,t⟩ := huecos p A l B
  exact ⟨_,t 0⟩

end CodexBAvocetasUnaSubprogresionEnteraPierde
#print axioms CodexBAvocetasUnaSubprogresionEnteraPierde.rivales
#print axioms CodexBAvocetasUnaSubprogresionEnteraPierde.huecos
#print axioms CodexBAvocetasUnaSubprogresionEnteraPierde.pierde
