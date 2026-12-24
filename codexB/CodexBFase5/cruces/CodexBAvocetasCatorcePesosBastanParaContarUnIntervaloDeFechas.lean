import CodexBAvocetasDosPesosDecidenElCalendarioDeLosDosUltimosFirmes

/- Codex B · R1695 · Avocetas. Para índices desde dos el paso de siete gana cuatro o cinco grados de peso. La segunda opción da las fechas y se cuenta sólo con los siete pesos de cada extremo. -/
namespace CodexBAvocetasCatorcePesosBastanParaContarUnIntervaloDeFechas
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
open CodexBAvocetasDosPesosDecidenElCalendarioDeLosDosUltimosFirmes (Calendario fecha exacto vuelven agenda siete)

instance (i : ℕ) : Decidable (Calendario i) := by unfold Calendario;infer_instance
def banda (i : ℕ) := ∑s ∈ range 7,minimo (8+i+s)
def fechas (a n : ℕ) := (range n).filter fun j=>Calendario (a+j)

theorem ventana (i : ℕ) :
    banda (i+1)+minimo (8+i)=banda i+minimo (8+i+7) := by
  have a := sum_range_add (fun s=>minimo (8+i+s)) 1 7
  rw [show 1+7=7+1 by decide,sum_range_succ,sum_range_one] at a
  have b : banda (i+1)=∑s ∈ range 7,minimo (8+i+(1+s)) := by
    apply sum_congr rfl
    intro j _
    rw [show 8+(i+1)+j=8+i+(1+j) by omega]
  rw [b,add_comm,banda]
  exact a.symm

theorem cuenta (l : 2≤a) (n : ℕ) :
    (fechas a n).card+4*n+banda a=banda (a+n) := by
  induction n with
  | zero => simp [fechas]
  | succ n ih =>
    have z := ventana (a+n)
    have u := siete (8+(a+n))
    have g : n∉fechas a n := fun h=>(lt_irrefl _) (mem_range.mp (mem_filter.mp h).1)
    rw [←add_assoc a n 1]
    by_cases h : Calendario (a+n)
    · have b : fechas a (n+1)=insert n (fechas a n) := by
        simp [fechas,range_add_one,filter_insert,h]
      rw [b,card_insert_of_notMem g]
      unfold Calendario at h
      omega
    have b : fechas a (n+1)=fechas a n := by simp [fechas,range_add_one,filter_insert,h]
    rw [b]
    unfold Calendario at h
    omega

theorem frecuencias : Calendario 3 ∧ ¬Calendario 4 ∧ ¬Calendario 5 ∧ Calendario 6 ∧
    Calendario 9 ∧ ¬Calendario 10 ∧ Calendario 11 ∧ Calendario 12 ∧ Calendario 673 := by
  decide +kernel

end CodexBAvocetasCatorcePesosBastanParaContarUnIntervaloDeFechas
#print axioms CodexBAvocetasCatorcePesosBastanParaContarUnIntervaloDeFechas.ventana
#print axioms CodexBAvocetasCatorcePesosBastanParaContarUnIntervaloDeFechas.cuenta
#print axioms CodexBAvocetasCatorcePesosBastanParaContarUnIntervaloDeFechas.frecuencias
