import CodexBAvocetasUnaSubprogresionEnteraPierde

/- Codex B · R1500 · Avocetas. A fecha positiva fija hay ganadores arbitrariamente altos pero no hay una sola progresión infinita de ganadores. Falla todo período eventual. -/
namespace CodexBAvocetasNingunPeriodoParaLosGanadoresSinPlazo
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
open CodexBAvocetasUnaSubprogresionEnteraPierde (Huecos rivales huecos)

theorem ambos (p : 0<d) (l : 0<A) (L : ℕ) :
    ∃n>L,Solo d n ∧ ∃j>0,¬Solo d (n+A*j) := by
  obtain ⟨n,t,v⟩ := sin_techo p L
  obtain ⟨j,h⟩ := CodexBAvocetasUnaSubprogresionEnteraPierde.pierde p l n
  have z : 0<j := by
    by_contra! g
    rw [show j=0 by omega,mul_zero,zero_add] at h
    exact h v
  exact ⟨n,t,v,j,z,by rwa [add_comm]⟩

theorem imposible (p : 0<d) (l : 0<A) (L : ℕ) :
    ¬∀n>L,Solo d n → Solo d (n+A) := by
  intro h
  obtain ⟨n,t,v,j,u,g⟩ := ambos p l L
  apply g
  clear g u
  induction j with
  | zero => simpa using v
  | succ j ih =>
    rw [Nat.mul_succ,←add_assoc]
    exact h _ (by omega) ih

theorem rompe (p : 0<d) (l : 0<A) (L : ℕ) :
    ∃n>L,Solo d n ∧ ¬Solo d (n+A) := by
  by_contra! b
  exact imposible p l L b

end CodexBAvocetasNingunPeriodoParaLosGanadoresSinPlazo
#print axioms CodexBAvocetasNingunPeriodoParaLosGanadoresSinPlazo.ambos
#print axioms CodexBAvocetasNingunPeriodoParaLosGanadoresSinPlazo.imposible
#print axioms CodexBAvocetasNingunPeriodoParaLosGanadoresSinPlazo.rompe
