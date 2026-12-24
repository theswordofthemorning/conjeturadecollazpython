import CodexBAvocetasUnCertificadoCortoParaCadaAltura

/- Codex B · R1416 · Avocetas. En el plazo 81 se obtiene la equivalencia para todos los enteros mayores que uno, sin excepciones pendientes. -/
namespace CodexBAvocetasNingunaOtraExcepcionEnOchentaYUno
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

theorem descenso (h : Elegida d n) (p : j≤d) : n≤ iterar j n := by
  have a := Nat.mul_le_mul_right n (firme h.1 j p)
  have t := (a.trans (Nat.le_add_right _ (extra j n))).trans_eq (identidad j n).symm
  exact Nat.le_of_mul_le_mul_left t (by positivity)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem inicial_81 : margen 81=2349 := by decide +kernel

theorem coincide : Coinciden 81 := by
  apply pequeno
  intro n a p
  rw [inicial_81] at a
  have h := List.all_eq_true.mp lista (n-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega : 2≤n)] at h
  obtain ⟨j,l,t⟩ := lectura h
  exact ⟨fun v=>False.elim (t.not_ge (no_baja v l)),
    fun v=>False.elim (t.not_ge (descenso v l))⟩

end CodexBAvocetasNingunaOtraExcepcionEnOchentaYUno
#print axioms CodexBAvocetasNingunaOtraExcepcionEnOchentaYUno.descenso
#print axioms CodexBAvocetasNingunaOtraExcepcionEnOchentaYUno.inicial_81
#print axioms CodexBAvocetasNingunaOtraExcepcionEnOchentaYUno.coincide
