import CodexBAvocetasLasCopiasReducenLaPerdidaDeTodaLaFamilia

/- Codex B · R1764 · Avocetas. El mismo plazo óptimo rige para todos los restos a la vez. -/
namespace CodexBAvocetasCadaListaDePerdidasVuelveConSusRepresentantesLejos
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial ultimo conjunto vuelve)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras existe)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina_coste)
open CodexBAvocetasLaPerdidaExactaDeUnCambio (diferencia todas)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (diferente)
open CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima (Copia subaditivo)
open CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior (Salto hay_salto)
open CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto (encuentra plazo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra (peso_final paridad distintos primera restaura)
open CodexBAvocetasElCalendarioQueCopiaHastaElUltimoExceso (firme sigue copia_iff mismo_exceso maxima)
open CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo (partida escala junta_coste compara)
open CodexBAvocetasLasCopiasReducenLaPerdidaDeTodaLaFamilia (margen total_copia acorta menor)

def Familia (d i : ℕ) := ∃x<2^i,Ras i x ∧
  (∀z,Extrema d z → Extrema (i+d) (junta i (d+1) x z)) ∧
  (∀y,Previa (i+d+1) (junta i (d+1) x y) ↔ Previa (d+1) y) ∧
  (∀y z,coste (i+d+1) (junta i (d+1) x y)-coste (i+d+1) (junta i (d+1) x z)=
      fase i*(coste (d+1) y-coste (d+1) z))

theorem completa (d i : ℕ) : Familia d i ↔ Copia d i := by
  constructor
  · rintro ⟨x,_,w,e,_⟩
    obtain ⟨z,_,u⟩ := hay d
    exact (maxima w u).mp (e z u)
  intro a
  obtain ⟨x,l,w⟩ := existe i
  refine ⟨x,l,w,fun _ t=>(maxima w t).mpr a,fun _=>sigue w a,?_⟩
  intro y z
  rw [add_assoc]
  exact compara w _ _ _

theorem exacto (h : Salto d a r b s) (B : ℕ) :
    (∀n,∃i,n≤ i ∧ i<n+B ∧ Familia d i) ↔ a≤B := by
  simp only [completa,plazo h]

theorem cabe (w : Ras i z) (l : 2≤ i) : 1<z := by
  have e := (previa w) 2 (by omega)
  by_contra! p
  rcases (by omega : z=0 ∨ z=1) with rfl|rfl <;> revert e <;> decide +kernel

theorem lejos (w : Ras i x) (l : 2*L+1≤ i) (q : 2≤ i) (h y : ℕ) :
    2^L<3*junta i h x y+2*L+3 := by
  let z := junta i h x y
  have v : Ras i z := primera w _ _
  have a : Previa (2*L+1+1) z := fun j t=>previa v j (by omega)
  by_contra! e
  obtain ⟨j,m,t⟩ := CodexBAvocetasDosVecesLaLongitudBinariaSinHipotesisDeAcuerdo.falla
    (L:=L) (m:=0) (cabe v q) a (by dsimp [z];omega) (by omega)
  exact t.ne (v _ (by omega)).symm

end CodexBAvocetasCadaListaDePerdidasVuelveConSusRepresentantesLejos
#print axioms CodexBAvocetasCadaListaDePerdidasVuelveConSusRepresentantesLejos.completa
#print axioms CodexBAvocetasCadaListaDePerdidasVuelveConSusRepresentantesLejos.exacto
#print axioms CodexBAvocetasCadaListaDePerdidasVuelveConSusRepresentantesLejos.cabe
#print axioms CodexBAvocetasCadaListaDePerdidasVuelveConSusRepresentantesLejos.lejos
