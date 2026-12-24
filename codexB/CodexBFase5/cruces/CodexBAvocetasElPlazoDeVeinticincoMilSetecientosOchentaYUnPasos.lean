import CodexBAvocetasPlazosEntreSetentaYDosYMilCincuentaYTresPasos

/- Codex B · R1827 · Avocetas. Desde 1054 hasta 1610 el plazo es 25781. También vale para los bloques que cubren esos largos. -/
namespace CodexBAvocetasElPlazoDeVeinticincoMilSetecientosOchentaYUnPasos
open Finset
open CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito (Grupo encadena)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso fase rango)
open CodexBAvocetasDosCortesNuevosEnCadaPaso (rejilla estan origen)
open CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion (Clave acuerdan acuerdo acota encuentra)
open CodexBAvocetasLaCuentaDeLasPalabrasDesdeCualquierFecha (Desde Exacta cuenta frecuente)
open CodexBAvocetasLaClaveBastaParaCopiarTodaLaTabla (Tabla misma)
open CodexBAvocetasCadaTablaPermiteRecuperarSuClave (exacta cuenta_tablas)
open CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo (bloque juntar lectura_completa equivalente tres cuenta_bloques)
variable {h i j k n p q r s t B H L P : ℕ}
variable {X : Type}
open CodexBAvocetasTodaLaListaVuelvePeroSinPeriodoComun (todos calendario rompe sin_periodo)
open CodexBAvocetasDosPuntosQueNuncaSeAlcanzanEntreSi (rev)
open CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo (Ajuste)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho inferior)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo alcanza)
open CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque (por_debajo)
variable {d e a b : ℕ}
variable {α β θ η ω δ : ℚ}
open CodexBAvocetasCompararCadaCorteSoloConLosDosPrimeros (Reserva cabe sube separa mueve)
open CodexBAvocetasElPlazoParaVisitarTodasLasCeldas (Cubre intervalo protege cubierta)
open CodexBAvocetasLaParejaQueImpideReducirElPlazo (estrecho necesario exacto)
open CodexBAvocetasUnaPruebaDeLosPlazosParaUnIntervaloDeLargos (puntos pasa columnas escudo controla serie tramo)
open CodexBAvocetasPlazosExactosDeDosASetentaYUnPasos (cuatro seis doce setenta)
open CodexBAvocetasPlazosEntreSetentaYDosYMilCincuentaYTresPasos (cuatrocientos quinientos mil)

set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

theorem mil_seiscientos {f : ℕ → X} (e : Exacta B h f) (u : 1054≤h) (v : h≤1610) :
    Cubre B f L ↔ 25781≤L := by
  have w : Ancho (1/3) (3^664/2^1054) 24727 15601 25781 16266 := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> decide +kernel
  have t := tramo (L:=L) e u v (α:=1/3) (β:=3^664/2^1054)
    (by rw [mem_insert,columnas];decide +kernel)
    (by rw [columnas];decide +kernel) (by decide +kernel) w (by decide +kernel)
  have z : techo (1/3) (3^664/2^1054) 24727 15601 25781 16266=25781 := by decide +kernel
  rwa [z] at t

theorem salto (u : 3≤h) (v : 0<H) (i : 1054≤h+H-1) (j : h+H-1≤1610)
    (t : 1≤B) : Cubre B (bloque h H) L ↔ 25781≤L :=
  mil_seiscientos (lectura_completa u v t) i j

end CodexBAvocetasElPlazoDeVeinticincoMilSetecientosOchentaYUnPasos
#print axioms CodexBAvocetasElPlazoDeVeinticincoMilSetecientosOchentaYUnPasos.mil_seiscientos
#print axioms CodexBAvocetasElPlazoDeVeinticincoMilSetecientosOchentaYUnPasos.salto
