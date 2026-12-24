import CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir

/- Codex B · R1860 · Avocetas. La última diferencia activa del presupuesto fija la reserva de tritos. Para hallarla basta mirar a lo sumo tres posiciones. -/
namespace CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas misma)
open CodexBAvocetasElEncuentroQueInvierteLasDosPendientes (Vuelco orden siempre)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (Seguro real)
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero alta)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial razon)
open CodexBAvocetasSoloCuentanLosTritosDelRetraso (tritos acota mon exceso)
open CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion (arriba abajo)
open CodexBAvocetasElPeriodoReducidoDeLosDosRelojes (paso trozo)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza primera alcanza fijo)
open CodexBAvocetasCuandoDesaparecenTodosLosTritos (sube_previa)
open CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios (cabe tres)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica llega)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto distinta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa activa iguala inferior fase_mayor compatible)
open CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva (tarde peso_tarde)
open CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno (temprano peso_temprano)
open CodexBAvocetasUnSoloCalendarioParaLasDosFechasDeUnaEsquina (inicial primera_esquina despues antes)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno no_juntas aparece retorno)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj salta unica_direccion cambia nunca)

def ultima : ℕ → ℕ
  | 0 => 0
  | g+1 => if 2^(g+1)≤3^tritos (g+1) then g+1 else ultima g

def cupo (g : ℕ) := minimo (ultima g)

theorem activa_ultima (g : ℕ) : Activa (ultima g) := by
  induction g with
  | zero => unfold Activa;decide +kernel
  | succ g ih =>
    rw [ultima]
    split
    · assumption
    exact ih

theorem le_ultima (g : ℕ) : ultima g≤g := by
  induction g with
  | zero => exact le_rfl
  | succ g ih => rw [ultima];split <;> omega

theorem mayor_ultima (a : Activa s) (l : s≤g) : s≤ultima g := by
  induction g with
  | zero => exact l
  | succ g ih =>
    rw [ultima]
    split
    · exact l
    next v =>
      have t : s≠g+1 := by rintro rfl;exact v a
      exact ih (by omega)

theorem cerca (g : ℕ) : g≤ultima g+2 := by
  rcases le_or_gt g 2 with t|t
  · omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤g by omega)
  rw [add_comm 2 j] at *
  rcases nunca (show 0<j by omega) with a|a|a
  · have h := mayor_ultima a (show j≤j+2 by omega);omega
  · have h := mayor_ultima a (show j+1≤j+2 by omega);omega
  have h := mayor_ultima a le_rfl
  omega

theorem exacta (a : Activa g) : ultima g=g :=
  le_antisymm (le_ultima _) (mayor_ultima a le_rfl)

theorem cuenta (m : Inicial n d k x) (b : k≤d+g) :
    k≤d+ultima g ∧ peso k x≤peso d n+cupo g := by
  have l : k≤d+ultima g := by
    rcases le_total k d with t|t
    · omega
    have a := mayor_ultima ((fase_mayor _).mpr (peso_tarde m t).1)
      (show k-d≤g by omega)
    omega
  exact ⟨l,by rw [cupo,iguala (activa_ultima g)];exact exceso m l⟩

end CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos
#print axioms CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos.activa_ultima
#print axioms CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos.le_ultima
#print axioms CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos.mayor_ultima
#print axioms CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos.cerca
#print axioms CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos.exacta
#print axioms CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos.cuenta
