import CodexBAvocetasPlazosExactosDeDosASetentaYUnPasos

/- Codex B · R1826 · Avocetas. Los siguientes tres saltos ya requieren comparar potencias con decenas de miles de bits. -/
namespace CodexBAvocetasPlazosEntreSetentaYDosYMilCincuentaYTresPasos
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

set_option maxHeartbeats 24000000
set_option maxRecDepth 14000

theorem cuatrocientos {f : ℕ → X} (e : Exacta B h f) (u : 72≤h) (v : h≤497) :
    Cubre B f L ↔ 3647≤L := by
  have w : Ancho (1/3) (3^44/(5*2^69)) 2593 1636 1054 665 := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> decide +kernel
  have t := tramo (L:=L) e u v (α:=1/3) (β:=3^44/(5*2^69))
    (by rw [mem_insert,columnas];decide +kernel)
    (by rw [columnas];decide +kernel) (by decide +kernel) w (by decide +kernel)
  have z : techo (1/3) (3^44/(5*2^69)) 2593 1636 1054 665=3647 := by decide +kernel
  rwa [z] at t

theorem quinientos {f : ℕ → X} (e : Exacta B h f) (u : 498≤h) (v : h≤556) :
    Cubre B f L ↔ 23673≤L := by
  have w : Ancho (4/5) (3^314/2^498) 22619 14271 1054 665 := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> decide +kernel
  have t := tramo (L:=L) e u v (α:=4/5) (β:=3^314/2^498)
    (by rw [mem_insert,columnas];decide +kernel)
    (by rw [columnas];decide +kernel) (by decide +kernel) w (by decide +kernel)
  have z : techo (4/5) (3^314/2^498) 22619 14271 1054 665=23673 := by decide +kernel
  rwa [z] at t

theorem mil {f : ℕ → X} (e : Exacta B h f) (u : 557≤h) (v : h≤1053) :
    Cubre B f L ↔ 24727≤L := by
  have w : Ancho (3^351/(5*2^554)) (1) 23673 14936 1054 665 := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> decide +kernel
  have t := tramo (L:=L) e u v (α:=3^351/(5*2^554)) (β:=1)
    (by rw [mem_insert,columnas];decide +kernel)
    (by rw [columnas];decide +kernel) (by decide +kernel) w (by decide +kernel)
  have z : techo (3^351/(5*2^554)) (1) 23673 14936 1054 665=24727 := by decide +kernel
  rwa [z] at t

end CodexBAvocetasPlazosEntreSetentaYDosYMilCincuentaYTresPasos
#print axioms CodexBAvocetasPlazosEntreSetentaYDosYMilCincuentaYTresPasos.cuatrocientos
#print axioms CodexBAvocetasPlazosEntreSetentaYDosYMilCincuentaYTresPasos.quinientos
#print axioms CodexBAvocetasPlazosEntreSetentaYDosYMilCincuentaYTresPasos.mil
