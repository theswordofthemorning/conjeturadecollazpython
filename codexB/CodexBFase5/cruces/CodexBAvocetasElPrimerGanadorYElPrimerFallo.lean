import CodexBAvocetasElPrimerGanadorMayorQueUno

/- Codex B · R1475 · Avocetas. El primer ganador se estabiliza exactamente si falla Collatz y en tal caso su valor estable es el menor contraejemplo. -/
namespace CodexBAvocetasElPrimerGanadorYElPrimerFallo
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

theorem base (L d : ℕ) : Resuelto L d ↔ L<primero d := by
  constructor
  · intro a
    exact lt_of_not_ge fun h=>a _ (CodexBAvocetasElPrimerGanadorMayorQueUno.propio d).1 h
      (CodexBAvocetasElPrimerGanadorMayorQueUno.propio d).2
  intro a n p b v
  exact a.not_ge ((CodexBAvocetasElPrimerGanadorMayorQueUno.manda p v).trans b)

theorem anterior (d : ℕ) : Intervalo (primero d) := by
  have u := si_pierden (previo d)
  have v := (CodexBAvocetasElPrimerGanadorMayorQueUno.propio d).1
  rw [Nat.sub_add_cancel (by omega)] at u
  exact u

theorem global : Collatz ↔ ∀L,∃D,∀d≥D,L<primero d := by
  constructor
  · intro h L
    obtain ⟨D,t⟩ := agota h L
    exact ⟨D,fun d l=>(base ..).mp (fun n p b=>t d l n b p)⟩
  intro h n p
  obtain ⟨D,t⟩ := h n
  exact anterior D n p (t _ le_rfl)

theorem fijo (q : 1<n) :
    (∃D,∀d≥D,primero d=n) ↔ Intervalo n ∧ ¬IgualdadIdentitaria.LlegaA1 n := by
  constructor
  · rintro ⟨D,t⟩
    have a := anterior D
    rw [t _ le_rfl] at a
    have v : Fondo n := by
      intro j
      have h := (CodexBAvocetasElPrimerGanadorMayorQueUno.propio (D+j)).2
      rw [t _ (by omega)] at h
      exact precede h (by omega)
    exact ⟨a,CodexBAvocetasElMinimoEnteroDeLasLlegadas.fuerza q v⟩
  rintro ⟨h,t⟩
  obtain ⟨D,b⟩ := CodexBAvocetasLaRespuestaFinalDeTodasLasCopias.uniforme n
  refine ⟨D,fun d l=>?_⟩
  have v : primero d≤n := le_of_not_gt fun u=>t (anterior d n (by omega) u)
  have a := CodexBAvocetasElPrimerGanadorMayorQueUno.propio d
  refine v.antisymm (le_of_not_gt ?_)
  intro r
  have z := (b d l _ v).1.mp a.2
  exact CodexBAvocetasElMinimoEnteroDeLasLlegadas.fuerza a.1 z
    (h _ (lt_trans (by decide) a.1) r)

end CodexBAvocetasElPrimerGanadorYElPrimerFallo
#print axioms CodexBAvocetasElPrimerGanadorYElPrimerFallo.base
#print axioms CodexBAvocetasElPrimerGanadorYElPrimerFallo.anterior
#print axioms CodexBAvocetasElPrimerGanadorYElPrimerFallo.global
#print axioms CodexBAvocetasElPrimerGanadorYElPrimerFallo.fijo
