import CodexBAvocetasLaProgresionQueContieneLaUltimaPareja

/- Codex B · R1694 · Avocetas. La fecha de la rama corta es nueve más el índice. A partir del índice dos es posible precisamente cuando el peso mínimo gana cinco en siete pasos. -/
namespace CodexBAvocetasDosPesosDecidenElCalendarioDeLosDosUltimosFirmes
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
open CodexBAvocetasLaProgresionQueContieneLaUltimaPareja (larga corta comun base_a base_b orden cercanas par formulas proporciones)

def Calendario (i : ℕ) := 2≤ i ∧ minimo (8+i+7)=minimo (8+i)+5

theorem siete (j : ℕ) :
    minimo j+4≤minimo (j+7) ∧ minimo (j+7)≤minimo j+5 := by
  constructor
  · apply le_of_not_gt
    intro e
    have p := piso (j+7)
    have q := Nat.pow_le_pow_right (by decide : 0<3)
      (show minimo (j+7)≤minimo j+3 by omega)
    rw [pow_add] at p
    rw [pow_add] at q
    have u := estricto j
    norm_num at p q
    omega
  apply Nat.clog_le_of_le_pow
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul (piso j) (by decide)

theorem fecha : Faltan 14 11 8 7 i ↔ Calendario i := by
  have a : 7≤minimo (8+i) ↔ 2≤ i := by
    constructor
    · intro g
      by_contra! t
      have p := monotono (show 8+i≤9 by omega)
      have q : minimo 9=6 := by decide +kernel
      omega
    exact fun h=>(by decide +kernel : 7≤minimo 10).trans (monotono (by omega))
  have b := siete (8+i)
  unfold Faltan Calendario
  rw [a,show 14+i+1=8+i+7 by omega]
  omega

theorem exacto : (∃t,Empareja 14 8 i (larga t) (corta t)) ↔ Calendario i := by
  rw [←fecha,←posible_iff base_a base_b orden (le_rfl : 11≤11) (by decide)]
  simp only [Paralelas,fun t=>(formulas t).1,fun t=>(formulas t).2.1]

theorem vuelven (h : Calendario i) :
    ∃t<2^(i+1),∀m,Empareja 14 8 i (larga (t+2^(i+1)*m)) (corta (t+2^(i+1)*m)) ∧
    (15+i≤m → Bajan 14 8 i (larga (t+2^(i+1)*m)) (corta (t+2^(i+1)*m))) := by
  have a := finales base_a base_b orden (le_rfl : 11≤11) (by decide) (fecha.mpr h)
  have e : max 14 8+i+1=15+i := by omega
  simpa only [e,Paralelas,fun t=>(formulas t).1,fun t=>(formulas t).2.1] using a

theorem agenda (t : 2≤ i) :
    ∃j,i<j ∧ j≤ i+3 ∧ Calendario j := by
  have s : 7≤minimo (8+i) := (by decide +kernel : 7≤minimo 10).trans (monotono (by omega))
  obtain ⟨j,l,r,f⟩ := tres_fechas cercanas s
  exact ⟨j,l,r,fecha.mp f⟩

end CodexBAvocetasDosPesosDecidenElCalendarioDeLosDosUltimosFirmes
#print axioms CodexBAvocetasDosPesosDecidenElCalendarioDeLosDosUltimosFirmes.siete
#print axioms CodexBAvocetasDosPesosDecidenElCalendarioDeLosDosUltimosFirmes.fecha
#print axioms CodexBAvocetasDosPesosDecidenElCalendarioDeLosDosUltimosFirmes.exacto
#print axioms CodexBAvocetasDosPesosDecidenElCalendarioDeLosDosUltimosFirmes.vuelven
#print axioms CodexBAvocetasDosPesosDecidenElCalendarioDeLosDosUltimosFirmes.agenda
