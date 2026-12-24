import CodexBAvocetasUnPasoFinalQueNoCambiaElDescenso

/- Codex B · R1881 · Avocetas. Se fijan los bits necesarios para cualquier pareja de plazos. Si se dispone de la base inversa hasta K, la fórmula del período mínimo eventual común es exacta sin excepciones. -/
namespace CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa distinta)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno no_juntas)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Gana Mejor decide_rectangulo)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas)
open CodexBAvocetasDecidirTodasLasEsquinasConLasListasCortas (examina primera)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo)
open CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible (vuelta todo)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (Base)
open CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo (Repite Desde)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun comun pasa posee forzoso)
open CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso (mejor_cero baja sin_pausa)
open CodexBAvocetasElPeriodoMinimoDeLosDosRelojes (binario)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {F : ℕ → Prop}
open CodexBAvocetasLasDosBasesQueSeSeparanAlPasoVeintidos (positiva negativa testigo tercero)
open CodexBAvocetasDesdeVeintidosSeNecesitaElTercerBit (escala tercer_bit)
open CodexBAvocetasLaRamaRivalEnLosUltimosTresImpares (regreso huella tres_impares)
open CodexBAvocetasSeNecesitanSietePasosParesParaEntrarPorElOtroLado (cota final_par excluye)
open CodexBAvocetasUnaUltimaParidadComunSePuedeQuitar (final_paso suprime ultimos)
open CodexBAvocetasHastaVeintiunoElTercerPasoNoSumaNada (de_dos hasta_veintiuno menor_caja)
open CodexBAvocetasUnPasoFinalQueNoCambiaElDescenso (previo reduce limite subcaja transfiere)

def bits (D K : ℕ) :=
  if K=0 then (if minimo D=minimo (D-1) then D-1 else D)
  else if D=3 ∧ K≤21 then 2 else D

def periodo (D K : ℕ) := vuelta (bits D K) K

theorem suficiente (t : periodo D K∣p) : Comun D K p := by
  unfold periodo bits at t
  split at t
  next r =>
    subst K
    split at t
    next u =>
      rcases Nat.eq_zero_or_pos D with rfl|v
      · exact comun t
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
      rw [Nat.succ_sub_one] at t u
      obtain ⟨q,rfl⟩ := t
      exact transfiere fun _ _ l _ z=>reduce u l z q
    exact comun t
  split at t
  next r =>
    obtain ⟨rfl,h⟩ := r
    obtain ⟨q,rfl⟩ := t
    exact transfiere fun _ _ l _ z=>menor_caja h l z q
  exact comun t

theorem obligatorio (t : Comun D K p) : 2^bits D K∣p := by
  unfold bits
  split
  next r =>
    subst K
    rcases Nat.eq_zero_or_pos D with rfl|v
    · simp
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
    rw [Nat.succ_sub_one]
    split
    next h => exact limite t h
    next h => exact sin_pausa t h
  next r =>
    have l : 1≤K := by omega
    split
    next a =>
      exact binario (subcaja t (by omega : 2≤D) le_rfl) l (by decide)
    next a =>
      by_cases w : D=3
      · subst D;exact tercer_bit t (by omega)
      exact binario t l w

theorem minimo_periodo (h : Base n H) (l : K≤H) :
    Comun D K p ↔ periodo D K∣p := by
  refine ⟨fun t=>?_,suficiente⟩
  exact ((show Nat.Coprime 2 3 by decide).pow (bits D K) (cupo K)).mul_dvd_of_dvd_of_dvd
    (obligatorio t) (posee t h l)

end CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes
#print axioms CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes.suficiente
#print axioms CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes.obligatorio
#print axioms CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes.minimo_periodo
