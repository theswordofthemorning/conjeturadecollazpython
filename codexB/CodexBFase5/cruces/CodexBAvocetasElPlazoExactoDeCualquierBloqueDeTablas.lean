import CodexBAvocetasUnaRecetaExactaParaElPlazoDeCadaLargo

/- Codex B · R1829 · Avocetas. Se reduce el plazo exacto para todos los bloques al de una tabla de mayor largo, con certificado de minimalidad. -/
namespace CodexBAvocetasElPlazoExactoDeCualquierBloqueDeTablas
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
open CodexBAvocetasElPlazoDeVeinticincoMilSetecientosOchentaYUnPasos (mil_seiscientos salto)
open CodexBAvocetasUnaRecetaExactaParaElPlazoDeCadaLargo (parejas razon minimiza garantia)

theorem calcula (u : 3≤h) (v : 0<H) :
    ∃α β a r b s,(α,β)∈parejas (h+H-1) ∧
      (∀y∈parejas (h+H-1),razon (α,β)≤razon y) ∧ Ancho α β a r b s ∧
      ∀B,1≤B → ∀L,(Cubre B (bloque h H) L ↔ techo α β a r b s≤L) ∧
        (Cubre B (Tabla (h+H-1)) L ↔ techo α β a r b s≤L) := by
  obtain ⟨⟨x,y⟩,m,t⟩ := minimiza (h+H-1)
  obtain ⟨c,l,_⟩ := mem_filter.mp m
  obtain ⟨g,z⟩ := mem_product.mp c
  have d : Intervalo x y := by
    refine ⟨?_,l,(estan z).2⟩
    change x∈insert (1/3) (rejilla (h+H-1)) at g
    rcases mem_insert.mp g with rfl|k
    · exact le_rfl
    exact (estan k).1.le
  obtain ⟨a,r,b,s,o⟩ := CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno.superior d
  refine ⟨x,y,a,r,b,s,m,t,o,fun B l₁ L=>?_⟩
  exact ⟨garantia (lectura_completa u v l₁) (by omega) m t o,
    garantia (exacta (by omega) l₁) (by omega) m t o⟩

theorem diez (p : 1≤B) : Cubre B (Tabla 10) L ↔ 149≤L :=
  doce (exacta (by decide) p) (by decide) (by decide)

theorem ejemplo (p : 1≤B) :
    (Desde B (bloque 10 148)).ncard=315 ∧ (Desde B (bloque 10 149)).ncard=317 ∧
    (Cubre B (bloque 10 148) L ↔ 3647≤L) ∧ (Cubre B (bloque 10 149) L ↔ 3647≤L) := by
  refine ⟨cuenta_bloques (by decide) (by decide) p,cuenta_bloques (by decide) (by decide) p,?_,?_⟩
  · exact cuatrocientos (lectura_completa (by decide) (by decide) p) (by decide) (by decide)
  exact cuatrocientos (lectura_completa (by decide) (by decide) p) (by decide) (by decide)

end CodexBAvocetasElPlazoExactoDeCualquierBloqueDeTablas
#print axioms CodexBAvocetasElPlazoExactoDeCualquierBloqueDeTablas.calcula
#print axioms CodexBAvocetasElPlazoExactoDeCualquierBloqueDeTablas.diez
#print axioms CodexBAvocetasElPlazoExactoDeCualquierBloqueDeTablas.ejemplo
