import CodexBAvocetasElPrimerRivalTardioSeMideAlAcabarElRetraso

/- Codex B · R1928 · Avocetas. Si el origen es divisible por tres elevado al peso mínimo del retraso, al rival se le resta un bloque binario. El resto es un natural positivo que conserva las paridades de todos los pasos extra. -/
namespace CodexBAvocetasRestarElBloqueTernarioDelOrigen
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasRecortarElIndice (suelo)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste estricto)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango positiva)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva (tarde)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta firme)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla paridad ultimo tramo valor cero siguiente)
open CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto (separar Supera)
open CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor (BajoTres esencial otra)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas sin_cita sin_busca)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
open CodexBAvocetasElPrimerRivalTardioSeMideAlAcabarElRetraso (finales soporte desfase aumento)

theorem crece (b : BajoTres d n) (m : Inicial n d (d+s) x) (t : 0<s) :
    3^(peso s x-minimo s)*n≤ iterar s x := by
  have a := aumento b m t
  rw [dobla,dobla,mul_add,mul_one,←mul_assoc,mul_comm _ 2,mul_assoc] at a
  have : 0<3^(peso s x-minimo s) := by positivity
  omega

theorem multiplo (b : BajoTres d (3^minimo s*N))
    (m : Inicial (3^minimo s*N) d (d+s) x) (t : 0<s) : 2^s*N≤x := by
  have r := (desfase b m t).2.2
  have a := crece b m t
  rw [←mul_assoc,←pow_add,Nat.sub_add_cancel r] at a
  have u := Nat.lt_of_mul_lt_mul_left (a.trans_lt (suelo s x))
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.le_of_lt_succ u)

theorem pasa (g : x=u+2^s*N) (v : i≤s) : peso i x=peso i u := by
  have e : x≡u [MOD 2^s] := by rw [g];simp [Nat.ModEq]
  exact CodexBAvocetasUnaPalabraParaCadaListaDePesos.decide_pesos.mp e i v

theorem empieza (m : Inicial n d (d+s) x) (t : 0<s) (g : x=u+2^s*N) :
    0<u ∧ Previa (s+1) u := by
  have a := CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj.firme m
  have p : Previa (s+1) u := by
    intro i l
    rw [←pasa g (by omega : i≤s)]
    exact a i (by omega)
  have v := p 1 (by omega)
  refine ⟨?_,p⟩
  by_contra! l
  simp [peso,show u=0 by omega] at v

end CodexBAvocetasRestarElBloqueTernarioDelOrigen
#print axioms CodexBAvocetasRestarElBloqueTernarioDelOrigen.crece
#print axioms CodexBAvocetasRestarElBloqueTernarioDelOrigen.multiplo
#print axioms CodexBAvocetasRestarElBloqueTernarioDelOrigen.pasa
#print axioms CodexBAvocetasRestarElBloqueTernarioDelOrigen.empieza
