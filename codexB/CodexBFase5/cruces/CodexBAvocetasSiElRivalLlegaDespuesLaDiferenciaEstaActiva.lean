import CodexBAvocetasElRelojDeLasDiferenciasAdmisibles

/- Codex B · R1856 · Avocetas. Cuando la hora rival es mayor, la diferencia pertenece al calendario activo y el peso aumenta en la cantidad exacta que predice la guía. -/
namespace CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva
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

theorem tarde (m : Inicial n d (d+s) x) :
    Activa s ∧ peso (d+s) x=peso d n+minimo s := by
  have p : 2^s*3^peso d n≤3^peso (d+s) x := by
    have b := inferior m.1
    rw [pow_add,mul_assoc] at b
    exact Nat.le_of_mul_le_mul_left b (by positivity)
  have h : peso d n≤peso (d+s) x := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans p
  obtain ⟨w,e⟩ := Nat.exists_eq_add_of_le h
  have u := exceso m (g:=s) le_rfl
  rw [e,pow_add] at p
  rw [e] at u
  have l : 2^s≤3^w := by
    rw [mul_comm] at p
    exact Nat.le_of_mul_le_mul_left p (by positivity)
  obtain ⟨a,b,_⟩ := activa l ((tres s w).mp (by omega))
  exact ⟨a,by rw [b,e]⟩

theorem peso_tarde (m : Inicial n d k x) (h : d≤k) :
    2/3≤fase (k-d) ∧ peso k x=peso d n+minimo (k-d) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,←fase_mayor]
  exact tarde m

end CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva
#print axioms CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva.tarde
#print axioms CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva.peso_tarde
