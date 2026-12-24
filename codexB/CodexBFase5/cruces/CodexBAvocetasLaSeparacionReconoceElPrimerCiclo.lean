import CodexBAvocetasSiSeSeparanElFalloEsDefinitivo

/- Codex B · R1479 · Avocetas. Hay una separación en alguna fecha exactamente si el menor contraejemplo existe y termina repitiendo. -/
namespace CodexBAvocetasLaSeparacionReconoceElPrimerCiclo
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

def MenorFallo (n : ℕ) :=
  1<n ∧ Intervalo n ∧ ¬IgualdadIdentitaria.LlegaA1 n

theorem corte (v : ¬Libre n) : ∃D,Repite D n := by
  obtain ⟨d,k,l,e⟩ := (CodexBAvocetasCuandoUnaLlegadaSeAdelanta.temprano ..).mp
    ((CodexBAvocetasCuandoUnaLlegadaSeAdelanta.repite n).mpr v)
  exact ⟨d,k,d,l,le_rfl,e⟩

theorem caracteriza (n : ℕ) :
    MenorFallo n ∧ ¬Libre n ↔
    ∃d,0<d ∧ primero d=n ∧ primero d<abierto d := by
  constructor
  · rintro ⟨⟨q,b,a⟩,v⟩
    obtain ⟨D,t⟩ := (CodexBAvocetasElPrimerGanadorYElPrimerFallo.fijo q).mpr ⟨b,a⟩
    obtain ⟨K,h⟩ := corte v
    let d := D+K+1
    have p : 0<d := Nat.succ_pos _
    have e := t d (by dsimp [d];omega)
    refine ⟨d,p,e,(exacta p).mpr ?_⟩
    rw [e]
    exact CodexBAvocetasLaBaseYLasCopiasEnUnaSolaVuelta.extiende h (by dsimp [d];omega)
  rintro ⟨d,p,rfl,l⟩
  obtain ⟨u,t,v⟩ := ciclo p l
  exact ⟨⟨(CodexBAvocetasElPrimerGanadorMayorQueUno.propio d).1,u,t⟩,v⟩

theorem iguales (h : Collatz) (p : 0<d) : primero d=abierto d := by
  refine (orden p).1.antisymm (le_of_not_gt ?_)
  intro l
  exact (ciclo p l).2.1 (h _ (lt_trans (by decide) (CodexBAvocetasElPrimerGanadorMayorQueUno.propio d).1))

end CodexBAvocetasLaSeparacionReconoceElPrimerCiclo
#print axioms CodexBAvocetasLaSeparacionReconoceElPrimerCiclo.corte
#print axioms CodexBAvocetasLaSeparacionReconoceElPrimerCiclo.caracteriza
#print axioms CodexBAvocetasLaSeparacionReconoceElPrimerCiclo.iguales
