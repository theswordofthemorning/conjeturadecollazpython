import CodexBAvocetasLaSeparacionReconoceElPrimerCiclo

/- Codex B · R1480 · Avocetas. Si el menor contraejemplo se fuga, los dos primeros índices coinciden a todas las fechas positivas y los tres índices quedan fijados. -/
namespace CodexBAvocetasSiElPrimerFalloSeFuga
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
open CodexBAvocetasLaSeparacionReconoceElPrimerCiclo (MenorFallo caracteriza iguales)

theorem iguales (h : MenorFallo n) (v : Libre n) (p : 0<d) :
    primero d=abierto d := by
  refine (orden p).1.antisymm (le_of_not_gt ?_)
  intro l
  obtain ⟨a,b,t⟩ := ciclo p l
  have q := (CodexBAvocetasElPrimerGanadorMayorQueUno.propio d).1
  obtain ⟨c,u,g⟩ := h
  rcases lt_trichotomy n (primero d) with e|e|e
  · exact g (a _ (by omega) e)
  · exact t (e ▸ v)
  exact b (u _ (by omega) e)

theorem extremos (h : MenorFallo n) (v : Libre n) :
    ∃D,∀d≥D,primero d=n ∧ abierto d=n ∧ mayor d+1=n := by
  obtain ⟨q,a,b⟩ := h
  obtain ⟨D,t⟩ := (CodexBAvocetasElPrimerGanadorYElPrimerFallo.fijo q).mpr ⟨a,b⟩
  refine ⟨D+1,fun d l=>?_⟩
  have p : 0<d := by omega
  have f := t d (by omega)
  have g := iguales ⟨q,a,b⟩ v p
  have r := hasta p
  have u := CodexBAvocetasLaFugaYElMayorCierre.evita v (by omega : 0<n) d
  exact ⟨f,g.symm.trans f,by omega⟩

theorem reconoce (q : 1<n) :
    MenorFallo n ∧ Libre n ↔ ∃D,∀d≥D,primero d=n ∧ abierto d=n := by
  refine ⟨?_,?_⟩
  · rintro ⟨h,v⟩
    obtain ⟨D,a⟩ := extremos h v
    exact ⟨D,fun d l=>⟨(a d l).1,(a d l).2.1⟩⟩
  rintro ⟨D,a⟩
  have h : MenorFallo n :=
    ⟨q,(CodexBAvocetasElPrimerGanadorYElPrimerFallo.fijo q).mp ⟨D,fun d l=>(a d l).1⟩⟩
  refine ⟨h,?_⟩
  by_contra t
  obtain ⟨d,p,_,u⟩ := (caracteriza n).mp ⟨h,t⟩
  have z := conserva p u (by omega : d≤D+d)
  obtain ⟨b,c⟩ := a (D+d) (by omega)
  omega

end CodexBAvocetasSiElPrimerFalloSeFuga
#print axioms CodexBAvocetasSiElPrimerFalloSeFuga.iguales
#print axioms CodexBAvocetasSiElPrimerFalloSeFuga.extremos
#print axioms CodexBAvocetasSiElPrimerFalloSeFuga.reconoce
