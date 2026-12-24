import CodexBAvocetasLaRepeticionQueSeparaLosDosIndices

/- Codex B · R1478 · Avocetas. Una separación detecta un ciclo no trivial y deja fijo para siempre el mínimo de los fallos. -/
namespace CodexBAvocetasSiSeSeparanElFalloEsDefinitivo
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza misma_clase positiva_x)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo)
open IgualdadIdentitaria (Collatz Identicos identicos_refl identicos_symm identicos_trans)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasUnIntervaloDeTresMediosSinGanadores (fin Franja Copia cubre agota)
open CodexBAvocetasLasCopiasPierdenEnLaPrimeraVuelta (Repite)
open CodexBAvocetasElTestDeUnaVueltaComun (si_pierden)
open CodexBAvocetasQuienEstrenaUnVertice (Nuevo prefijo inicio)
open CodexBAvocetasElMapaAntesDelCorte (mapa esta dentro)
open CodexBAvocetasLosEstrenosCuentanElCrecimiento (activos miembro reduce cantidad)
open CodexBAvocetasCerrarSinPedirSocioMenor (Completo sin_activos completo criterio franja)
open CodexBAvocetasLasDosPruebasConCualquierCierre (copia)
open CodexBAvocetasLaPendienteEnteraDeCadaMapa (pendiente inferior afin cero sin_fuga)
open CodexBAvocetasLaDiferenciaEntreDosIntervalos (mono)
open CodexBAvocetasElPrimerOrigenAlCorte (Llega menor llega cota propio gana desciende limite)
open CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos (tope cabe baja tramo)
open CodexBAvocetasBastaElPrimerPasoQueSale (Sale todos pocos)
open CodexBAvocetasLasPrimerasImagenesMaximas (maximo antes salida pleno)
open CodexBAvocetasElMayorExtremoQueCierra (futuro mayor logrado manda)
open CodexBAvocetasLosDosPredecesoresDeUnaVisita (retro inversa alcanza)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLeerElTopeAlReves (exacto corta multiplo)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo positivo anterior previa aislado)
open CodexBAvocetasSiLosAnterioresYaTienenSocio (Resuelto dos cubierto acorta sincroniza)
open CodexBAvocetasElPrimerGanadorMayorQueUno (primero previo solo hasta sube)
open CodexBAvocetasElPrimerGanadorYElPrimerFallo (base)
open CodexBAvocetasElPrimerMapaQueNoCierra (abierto falta orden)
open CodexBAvocetasLaRepeticionQueSeparaLosDosIndices (separa existe detecta exacta)

theorem firme (p : 0<d) (l : primero d<abierto d) : Fondo (primero d) := by
  apply (CodexBAvocetasElMinimoEnteroDeLasLlegadas.caracteriza _).mpr
  intro x h
  by_contra! t
  obtain ⟨k,e⟩ := CodexBAvocetasDespuesDeLaRepeticionSeVuelveAlPlazo.visita_final ((exacta p).mp l) (misma_clase h)
  exact solo p x t k e

theorem fija (p : 0<d) (l : primero d<abierto d) (t : d≤j) :
    primero j=primero d := by
  have h := CodexBAvocetasElPrimerGanadorMayorQueUno.manda (CodexBAvocetasElPrimerGanadorMayorQueUno.propio d).1 (firme p l j)
  exact h.antisymm (sube t)

theorem ciclo (p : 0<d) (l : primero d<abierto d) :
    Intervalo (primero d) ∧ ¬IgualdadIdentitaria.LlegaA1 (primero d) ∧ ¬Libre (primero d) :=
  ⟨CodexBAvocetasElPrimerGanadorYElPrimerFallo.anterior d,
    CodexBAvocetasElMinimoEnteroDeLasLlegadas.fuerza
      (CodexBAvocetasElPrimerGanadorMayorQueUno.propio d).1 (firme p l),
    CodexBAvocetasElPasoAnteriorALaVuelta.repite ((exacta p).mp l)⟩

theorem conserva (p : 0<d) (l : primero d<abierto d) (t : d≤j) :
    primero j<abierto j := by
  rw [fija p l t]
  exact l.trans_le (CodexBAvocetasElPrimerMapaQueNoCierra.sube t)

end CodexBAvocetasSiSeSeparanElFalloEsDefinitivo
#print axioms CodexBAvocetasSiSeSeparanElFalloEsDefinitivo.firme
#print axioms CodexBAvocetasSiSeSeparanElFalloEsDefinitivo.fija
#print axioms CodexBAvocetasSiSeSeparanElFalloEsDefinitivo.ciclo
#print axioms CodexBAvocetasSiSeSeparanElFalloEsDefinitivo.conserva
