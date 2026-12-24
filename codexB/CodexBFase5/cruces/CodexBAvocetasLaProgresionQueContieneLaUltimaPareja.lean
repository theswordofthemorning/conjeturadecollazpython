import CodexBAvocetasConUnaRazonDeHastaCuatroTerciosBastanTresFechas

/- Codex B · R1693 · Avocetas. Las dos últimas entradas del mapa de 44 bits son la copia 804 438 989 de dos progresiones que se reúnen a los catorce y ocho pasos. -/
namespace CodexBAvocetasLaProgresionQueContieneLaUltimaPareja
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasEmpezarDespuesDelMinimo (Firme)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza decide_pesos)
open CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido (Primer Corte mirar correcto verifica primero)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa estricto)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (Rama Orden Faltan Empareja minimo_le bajo monotono limite_peso firmeza ultima)
open CodexBAvocetasElPrimerCruceConjuntoExigeUnPesoExacto (despeja domina previa_sola condicion)
open CodexBAvocetasConstruirLaColaQueEsperaHastaLaFechaElegida (perfil hay_cola tipo)
open CodexBAvocetasMoverElDestinoSinRomperLaReunion (subir salida ramas libre una_vez)
open CodexBAvocetasUnaProgresionEnteraPorCadaFechaDeCrucePosible (Paralelas fabrica posible_iff misma_visita)
open CodexBAvocetasDeCruzarLaPendienteABajarRealmente (Descenso por_tamano por_acuerdo grande)
open CodexBAvocetasProgresionesConDosPrimerosDescensosEnElMismoDestino (Bajan finales)
open CodexBAvocetasElUmbralExactoDeLaFaseParaCruzarEnPareja (comparacion razon tope)
open CodexBAvocetasConUnaRazonDeHastaCuatroTerciosBastanTresFechas (Cercanas tras_pausa tres_fechas tarde)

def larga (t : ℕ) := 9455+16384*t
def corta (t : ℕ) := 11967+20736*t
def comun (t : ℕ) := 102242+177147*t

theorem base_a : Rama 14 11 9455 102242 := by
  obtain ⟨h,w,z⟩ := verifica (by decide +kernel : mirar 9455 14=(102242,11,true))
  refine ⟨fun i l=>?_,w,z⟩
  rcases lt_or_eq_of_le l with e|rfl
  · exact h i e
  rw [w]
  decide

theorem base_b : Rama 8 7 11967 102242 := by
  obtain ⟨h,w,z⟩ := verifica (by decide +kernel : mirar 11967 8=(102242,7,true))
  refine ⟨fun i l=>?_,w,z⟩
  rcases lt_or_eq_of_le l with e|rfl
  · exact h i e
  rw [w]
  decide

theorem orden : Orden 14 11 8 7 := by unfold Orden;decide
theorem cercanas : Cercanas 14 11 8 7 := by unfold Cercanas;decide

theorem formulas (t : ℕ) :
    subir 14 11 11 9455 t=larga t ∧ subir 8 7 11 11967 t=corta t ∧
      salida 11 102242 t=comun t := by
  unfold subir salida corta larga comun
  norm_num
  omega

theorem par (t : ℕ) :
    Rama 14 11 (larga t) (comun t) ∧ Rama 8 7 (corta t) (comun t) := by
  obtain ⟨a,b,c⟩ := formulas t
  rw [←a,←b,←c]
  exact ramas base_a base_b le_rfl (by decide) t

theorem proporciones (t : ℕ) :
    1<larga t ∧ larga t<corta t ∧ 81*larga t+33=64*corta t := by
  unfold larga corta
  omega

theorem del_mapa : larga 804438989=13179928405231 ∧ corta 804438989=16680846887871 ∧
    comun 804438989=142503953686625 := by decide +kernel

end CodexBAvocetasLaProgresionQueContieneLaUltimaPareja
#print axioms CodexBAvocetasLaProgresionQueContieneLaUltimaPareja.base_a
#print axioms CodexBAvocetasLaProgresionQueContieneLaUltimaPareja.base_b
#print axioms CodexBAvocetasLaProgresionQueContieneLaUltimaPareja.orden
#print axioms CodexBAvocetasLaProgresionQueContieneLaUltimaPareja.cercanas
#print axioms CodexBAvocetasLaProgresionQueContieneLaUltimaPareja.formulas
#print axioms CodexBAvocetasLaProgresionQueContieneLaUltimaPareja.par
#print axioms CodexBAvocetasLaProgresionQueContieneLaUltimaPareja.proporciones
#print axioms CodexBAvocetasLaProgresionQueContieneLaUltimaPareja.del_mapa
