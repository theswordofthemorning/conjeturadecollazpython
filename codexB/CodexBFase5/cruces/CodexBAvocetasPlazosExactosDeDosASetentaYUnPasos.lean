import CodexBAvocetasUnaPruebaDeLosPlazosParaUnIntervaloDeLargos

/- Codex B · R1825 · Avocetas. Cuatro intervalos de largos certificados por cálculo racional en el núcleo. -/
namespace CodexBAvocetasPlazosExactosDeDosASetentaYUnPasos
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

set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

theorem cuatro {f : ℕ → X} (e : Exacta B h f) (u : 2≤h) (v : h≤4) :
    Cubre B f L ↔ 27≤L := by
  have w : Ancho (3/4) (4/5) 8 5 19 12 := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> decide +kernel
  have t := tramo (L:=L) e u v (α:=3/4) (β:=4/5)
    (by rw [mem_insert,columnas];decide +kernel)
    (by rw [columnas];decide +kernel) (by decide +kernel) w (by decide +kernel)
  have z : techo (3/4) (4/5) 8 5 19 12=27 := by decide +kernel
  rwa [z] at t

theorem seis {f : ℕ → X} (e : Exacta B h f) (u : 5≤h) (v : h≤6) :
    Cubre B f L ↔ 27≤L := by
  have w : Ancho (4/5) (27/32) 8 5 19 12 := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> decide +kernel
  have t := tramo (L:=L) e u v (α:=4/5) (β:=27/32)
    (by rw [mem_insert,columnas];decide +kernel)
    (by rw [columnas];decide +kernel) (by decide +kernel) w (by decide +kernel)
  have z : techo (4/5) (27/32) 8 5 19 12=27 := by decide +kernel
  rwa [z] at t

theorem doce {f : ℕ → X} (e : Exacta B h f) (u : 7≤h) (v : h≤12) :
    Cubre B f L ↔ 149≤L := by
  have w : Ancho (1/3) (27/80) 65 41 84 53 := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> decide +kernel
  have t := tramo (L:=L) e u v (α:=1/3) (β:=27/80)
    (by rw [mem_insert,columnas];decide +kernel)
    (by rw [columnas];decide +kernel) (by decide +kernel) w (by decide +kernel)
  have z : techo (1/3) (27/80) 65 41 84 53=149 := by decide +kernel
  rwa [z] at t

theorem setenta {f : ℕ → X} (e : Exacta B h f) (u : 13≤h) (v : h≤71) :
    Cubre B f L ↔ 1054≤L := by
  have w : Ancho (4/5) (6561/8192) 485 306 569 359 := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> decide +kernel
  have t := tramo (L:=L) e u v (α:=4/5) (β:=6561/8192)
    (by rw [mem_insert,columnas];decide +kernel)
    (by rw [columnas];decide +kernel) (by decide +kernel) w (by decide +kernel)
  have z : techo (4/5) (6561/8192) 485 306 569 359=1054 := by decide +kernel
  rwa [z] at t

end CodexBAvocetasPlazosExactosDeDosASetentaYUnPasos
#print axioms CodexBAvocetasPlazosExactosDeDosASetentaYUnPasos.cuatro
#print axioms CodexBAvocetasPlazosExactosDeDosASetentaYUnPasos.seis
#print axioms CodexBAvocetasPlazosExactosDeDosASetentaYUnPasos.doce
#print axioms CodexBAvocetasPlazosExactosDeDosASetentaYUnPasos.setenta
