import CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva

/- Codex B · R1857 · Avocetas. Para una llegada rival positiva anterior a la propia, la diferencia más uno está activa y la fecha de diferencia tiene fase a lo sumo un medio. -/
namespace CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno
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

theorem temprano (m : Inicial n (k+s) k x) (p : 0<k) (r : 0<s) :
    fase s≤1/2 ∧ minimo s+peso k x=peso (k+s) n+1 := by
  let u := peso (k+s) n
  let w := peso k x
  have l : 3^u≤2^s*3^w := by
    have a := inferior m.1
    rw [pow_add,mul_assoc] at a
    exact Nat.le_of_mul_le_mul_left a (by positivity)
  have h : 2*(2^s*3^w)≤3*3^u := by
    have a := razon m p
    rw [pow_add,mul_assoc,mul_left_comm 2,mul_left_comm 3] at a
    exact Nat.le_of_mul_le_mul_left a (by positivity)
  have y : w≤u := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
    have z : 2≤2^s := by simpa using Nat.pow_le_pow_right (by decide : 0<2) r
    have b := Nat.mul_le_mul_right (3^w) z
    omega
  obtain ⟨z,q⟩ := Nat.exists_eq_add_of_le y
  rw [q,pow_add,mul_comm (3^w)] at h l
  have g : 3^z≤2^s := Nat.le_of_mul_le_mul_right l (by positivity)
  have t : 2*2^s≤3*3^z := by
    rw [←mul_assoc,←mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h (by positivity)
  have zt : 3^z<2^s := by
    obtain ⟨j,v⟩ := Nat.exists_eq_succ_of_ne_zero r.ne'
    exact g.lt_of_ne (by rw [v];exact (distinta j z).symm)
  have lo : 1/3<factor s (z+1) := by
    rw [factor,div_lt_div_iff₀ (by norm_num) (by positivity),one_mul,pow_succ]
    exact_mod_cast Nat.mul_lt_mul_of_pos_right zt (by decide : 0<3)
  have hi : factor s (z+1)≤1/2 := by
    rw [factor,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,pow_succ,
      mul_comm _ (2:ℚ),mul_comm ((3:ℚ)^z)]
    exact_mod_cast t
  have e := unica lo (hi.trans (by norm_num))
  change fase s≤1/2 ∧ minimo s+w=u+1
  rw [fase,e,q]
  exact ⟨hi,by omega⟩

theorem peso_temprano (m : Inicial n d k x) (p : 0<k) (r : k<d) :
    Activa (d-k+1) ∧ minimo (d-k)+peso k x=peso d n+1 := by
  obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le r.le
  subst d
  rw [Nat.add_sub_cancel_left]
  obtain ⟨a,b⟩ := temprano m p (by omega)
  have l : 1/3<fase s*factor 1 0 := by
    rw [show factor 1 0=2 by norm_num [factor]]
    linarith [(rango s).1]
  have u : fase s*factor 1 0≤1 := by
    rw [show factor 1 0=2 by norm_num [factor]];linarith
  rw [fase_mayor,llega l u,show factor 1 0=2 by norm_num [factor]]
  exact ⟨by linarith [(rango s).1],b⟩

end CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno
#print axioms CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno.temprano
#print axioms CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno.peso_temprano
