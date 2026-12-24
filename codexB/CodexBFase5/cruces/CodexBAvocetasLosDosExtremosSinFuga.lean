import CodexBAvocetasElDestinoQueDecideElSalto

/- Codex B · R1482 · Avocetas. El primer mapa abierto y el último completo crecen sin cota a la vez. Ambos detectan la ausencia de fuga. -/
namespace CodexBAvocetasLosDosExtremosSinFuga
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
open CodexBAvocetasSiSeSeparanElFalloEsDefinitivo (firme ciclo conserva)
open CodexBAvocetasLaSeparacionReconoceElPrimerCiclo (MenorFallo caracteriza)

theorem simultaneo (h : ∀n,0<n → ¬Libre n) (M : ℕ) :
    ∃D,∀d≥D,∀L≤M,Completo L d := by
  have a (L : ℕ) : ∃D,Completo L D := sin_fuga.mpr (cero.mpr (fun n p _=>h n p))
  induction M with
  | zero =>
    obtain ⟨D,v⟩ := a 0
    exact ⟨D,fun d l L b=>by rw [show L=0 by omega];exact futuro v l⟩
  | succ M ih =>
    obtain ⟨D,v⟩ := ih
    obtain ⟨K,b⟩ := a (M+1)
    refine ⟨max D K,fun d l L u=>?_⟩
    rcases eq_or_lt_of_le u with r|r
    · subst L;exact futuro b (by omega)
    exact v d (by omega) _ (by omega)

theorem ilimitado : (∀n,0<n → ¬Libre n) ↔ ∀M,∃D,∀d≥D,M<abierto d := by
  constructor
  · intro h M
    obtain ⟨D,v⟩ := simultaneo h M
    exact ⟨D,fun d l=>lt_of_not_ge (fun a=>(falta d).2 (v _ l _ a))⟩
  intro h
  apply CodexBAvocetasLaFugaYElMayorCierre.sin_techo.mpr
  intro M
  obtain ⟨D,b⟩ := h M
  refine ⟨D+1,fun d l=>?_⟩
  have t := b d (by omega)
  have a := (orden (by omega : 0<d)).2
  omega

end CodexBAvocetasLosDosExtremosSinFuga
#print axioms CodexBAvocetasLosDosExtremosSinFuga.simultaneo
#print axioms CodexBAvocetasLosDosExtremosSinFuga.ilimitado
