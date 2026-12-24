import CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra

/- Codex B · R1761 · Avocetas. Los pesos mínimos vuelven exactamente cuando la guía completa vuelve. -/
namespace CodexBAvocetasElCalendarioQueCopiaHastaElUltimoExceso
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

theorem firme (h : Previa (d+1) y) (w : Ras i x) :
    Previa (i+d+1) (junta i (d+1) x y) := by
  intro n p
  rcases le_or_gt n i with f|f
  · rw [inicial f,w n f]
    exact piso n
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le f.le
  rw [peso_final (by omega),w _ le_rfl]
  exact (piso _).trans (Nat.pow_le_pow_right (by decide)
    ((subaditivo ..).trans (Nat.add_le_add_left (limite h (by omega)) _)))

theorem sigue (w : Ras i x) (c : Copia d i) :
    Previa (i+d+1) (junta i (d+1) x y) ↔ Previa (d+1) y := by
  refine ⟨?_,fun h=>firme h w⟩
  intro h j l
  have a := limite h (show i+j< i+d+1 by omega)
  rw [peso_final l.le,w _ le_rfl,c j (by omega)] at a
  exact (piso j).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem mismo_exceso (w : Ras i x) (c : Copia d i) (l : j≤d) (y : ℕ) :
    peso (i+j) (junta i (d+1) x y)+minimo j=minimo (i+j)+peso j y := by
  rw [peso_final (by omega),w _ le_rfl,c j l]
  omega

theorem copia_iff (w : Ras i x) (u : Ras d y) :
    Ras (i+d) (junta i (d+1) x y) ↔ Copia d i := by
  constructor
  · intro a j l
    rw [←a (i+j) (by omega),peso_final (by omega),w _ le_rfl,u j l]
  intro c n l
  rcases le_or_gt n i with f|f
  · exact primera w _ _ n f
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le f.le
  rw [peso_final (by omega),w _ le_rfl,u j (by omega),c j (by omega)]

theorem maxima (w : Ras i x) (u : Extrema d y) :
    Extrema (i+d) (junta i (d+1) x y) ↔ Copia d i :=
  ⟨fun a=>(copia_iff w u.1).mp a.1,
    fun c=>⟨(copia_iff w u.1).mpr c,(paridad (by omega) ..).trans u.2⟩⟩

end CodexBAvocetasElCalendarioQueCopiaHastaElUltimoExceso
#print axioms CodexBAvocetasElCalendarioQueCopiaHastaElUltimoExceso.firme
#print axioms CodexBAvocetasElCalendarioQueCopiaHastaElUltimoExceso.sigue
#print axioms CodexBAvocetasElCalendarioQueCopiaHastaElUltimoExceso.mismo_exceso
#print axioms CodexBAvocetasElCalendarioQueCopiaHastaElUltimoExceso.copia_iff
#print axioms CodexBAvocetasElCalendarioQueCopiaHastaElUltimoExceso.maxima
