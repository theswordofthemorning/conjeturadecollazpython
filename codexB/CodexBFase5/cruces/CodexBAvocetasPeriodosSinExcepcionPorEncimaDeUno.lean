import CodexBAvocetasNingunaOtraExcepcionEnOchentaYUno

/- Codex B · R1417 · Avocetas. Basta que cada margen entre en el mínimo anterior para propagar la periodicidad a cualquier tramo seguido desde 81. -/
namespace CodexBAvocetasPeriodosSinExcepcionPorEncimaDeUno
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina producto)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida Menor test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz corta_menor)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence no_baja copia_menor)
open CodexBAvocetasElPrimerIndiceElegido (primero marca menos creciente positivo)
open CodexBAvocetasCuantoTiempoEsperaElPrimerIndice (umbral)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasCuandoElRecordBastaParaElIntervalo (necesaria)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo transfiere pareja)
open IgualdadIdentitaria (Identicos LlegaA1 llega_a_1_iff Collatz identicos_refl)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida crece)
open CodexBAvocetasUnIntervaloDeReunionesConUnMenor (borde inicial monotona cubre extiende)
open CodexBAvocetasLosVecinosDeLaFranjaDelMinimo (Pregunta Piso)
open CodexBAvocetasUnaListaEntreBordesAritmeticos (prefijo global)
open CodexBAvocetasCuandoElPrimerIndiceSuperaElBorde (vacia finito)
open CodexBAvocetasUnaPruebaDeDescensoAntesDelCorte (baja comprueba resuelve)
open CodexBAvocetasUnaPruebaDeDescensoAntesDelCorte (lectura)
open CodexBAvocetasLaBaseHastaElPisoOchentaYUno (lista)
open CodexBAvocetasLasExcepcionesDeUnPeriodoExacto (margen derecho misma)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo)
open CodexBAvocetasLaUnicaExcepcionEnElPeriodo (Coinciden pequeno varios)
open CodexBAvocetasNingunaOtraExcepcionEnOchentaYUno (descenso inicial_81 coincide)

theorem cadena (p : 81≤d) (h : ∀j, 81≤j → j<d → margen (j+1)<primero j) :
    Coinciden d := by
  induction d, p using Nat.le_induction with
  | base => exact coincide
  | succ d l ih =>
    have v := ih (fun j t a=>h j t (by omega))
    exact varios v (Nat.le_succ _) (h d l (by omega))

theorem periodo (p : 81≤d) (h : ∀j, 81≤j → j<d → margen (j+1)<primero j)
    (a : 1<x) (b : 1<y) (r : x%2^d=y%2^d) : Vence d x ↔ Vence d y :=
  CodexBAvocetasLaUnicaExcepcionEnElPeriodo.identidad (cadena p h) a b r

theorem unico (p : 81≤d) (h : ∀j, 81≤j → j<d → margen (j+1)<primero j)
    (a : 0<n) : (Vence d n ∧ ¬Vence d (n+2^d)) ↔ n=1 := by
  constructor
  · rintro ⟨v,t⟩
    by_contra b
    have g : 1<n := by omega
    exact t ((periodo p h g (lt_of_lt_of_le g (Nat.le_add_right n (2^d)))
      (Nat.add_mod_right ..).symm).mp v)
  rintro rfl
  exact CodexBAvocetasElUnoYLaPrimeraCopia.falla (by omega) (cadena p h)

end CodexBAvocetasPeriodosSinExcepcionPorEncimaDeUno
#print axioms CodexBAvocetasPeriodosSinExcepcionPorEncimaDeUno.cadena
#print axioms CodexBAvocetasPeriodosSinExcepcionPorEncimaDeUno.periodo
#print axioms CodexBAvocetasPeriodosSinExcepcionPorEncimaDeUno.unico
