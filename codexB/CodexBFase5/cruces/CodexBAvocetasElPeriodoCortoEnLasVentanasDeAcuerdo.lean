import CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios

/- Codex B · R1854 · Avocetas. El período reducido sirve para toda ventana de acuerdo, en particular para dos novenos y bajo las premisas de los ocho millones de pasos. -/
namespace CodexBAvocetasElPeriodoCortoEnLasVentanasDeAcuerdo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen (deshace empate)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas misma)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (Seguro real)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial opcion existe_inicial cola razon)
open CodexBAvocetasSoloCuentanLosTritosDelRetraso (tritos acota mon sube_peso exceso)
open CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion (paga arriba abajo traslada)
open CodexBAvocetasElPeriodoReducidoDeLosDosRelojes (paso trozo fecha ventana misma_ventana igual_esquina)
open CodexBAvocetasElEncuentroQueInvierteLasDosPendientes (Vuelco orden siempre)
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero minimo alta)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza primera alcanza previa fijo)
open CodexBAvocetasCuandoDesaparecenTodosLosTritos (sube_previa copia_real binaria estricta)
open CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios (cabe limites tres calculos)
open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Cuadrado)
open CodexBAvocetasDeLosDosConjuntosALaPeriodicidadEnDosRelojes (ocho)
open CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes (Censo)
open CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos (Datos36)
open CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso (franja)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (hasta_aqui completo)

theorem acuerdo (s : Cuadrado H) (p : 1<n) (a : D≤H) (l : K≤H) (q : ℕ) :
    Mismas D K n (n+paso D K*q) := by
  intro d u k v
  rw [s _ (show 1<n+paso D K*q by omega) d (u.trans a) k (v.trans l),
    s n p d (u.trans a) k (v.trans l),ventana u v q]

theorem dos_novenos (p : 1<n) (f : franja d n) (t : d+2≤301993)
    (a : D≤d+2) (l : K≤d+2) (q : ℕ) :
    Mismas D K n (n+paso D K*q) :=
  misma_ventana (hasta_aqui p f t) a l q

theorem todos (z : Rhin) (p : 1<n) (f : franja d n)
    (a : D≤d+2) (l : K≤d+2) (q : ℕ) :
    Mismas D K n (n+paso D K*q) :=
  misma_ventana (completo z p f) a l q

theorem ocho_millones (a : Datos36) (h : 2≤ i) (v : i≤1484) (u : Censo 44 i)
    (p : 1<n) (l : D≤8006262) (t : K≤8006262) (q : ℕ) :
    Mismas D K n (n+paso D K*q) :=
  acuerdo (ocho a h v u) p l t q

end CodexBAvocetasElPeriodoCortoEnLasVentanasDeAcuerdo
#print axioms CodexBAvocetasElPeriodoCortoEnLasVentanasDeAcuerdo.acuerdo
#print axioms CodexBAvocetasElPeriodoCortoEnLasVentanasDeAcuerdo.dos_novenos
#print axioms CodexBAvocetasElPeriodoCortoEnLasVentanasDeAcuerdo.todos
#print axioms CodexBAvocetasElPeriodoCortoEnLasVentanasDeAcuerdo.ocho_millones
