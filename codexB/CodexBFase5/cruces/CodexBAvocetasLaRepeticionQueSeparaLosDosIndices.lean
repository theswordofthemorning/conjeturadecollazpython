import CodexBAvocetasElPrimerMapaQueNoCierra

/- Codex B · R1477 · Avocetas. Que el primer ganador preceda al primer mapa abierto equivale a una repetición del ganador en ese mismo plazo. -/
namespace CodexBAvocetasLaRepeticionQueSeparaLosDosIndices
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

theorem separa (p : 0<d) :
    primero d<abierto d ↔ Completo (primero d) d := by
  have a := (CodexBAvocetasElPrimerGanadorMayorQueUno.propio d).1
  refine ⟨fun t=>CodexBAvocetasElPrimerMapaQueNoCierra.antes a t,?_⟩
  intro h
  exact lt_of_le_of_ne (orden p).1 fun e=>(falta d).2 (e ▸ h)

theorem existe (p : 0<d) : 2<primero d := by
  obtain ⟨a,b⟩ := CodexBAvocetasElPrimerGanadorMayorQueUno.propio d
  exact lt_of_le_of_ne a (fun e=>dos p (by rwa [←e] at b))

theorem detecta (p : 0<d) :
    Completo (primero d) d ↔ Repite d (primero d) := by
  have a := existe p
  constructor
  · intro h
    obtain ⟨x,b,l,k,u,e⟩ := dentro (h _ (by omega : 0<primero d) le_rfl d)
    rcases eq_or_lt_of_le l with q|q
    · subst x
      exact ⟨k,d,u,le_rfl,e⟩
    exact False.elim (solo p x q k e)
  intro t
  obtain ⟨i,j,l,u,e⟩ := t
  have s := CodexBAvocetasElPlazoDelRecintoFinito.recorta e u
  apply completo
  apply eq_empty_iff_forall_notMem.mpr
  intro n b
  have v := miembro.mp b
  rcases eq_or_lt_of_le v.2.1 with w|w
  · subst n
    exact v.2.2.2 _ v.1 le_rfl _ (by omega : i+(d-j)<d) s.symm
  have c := cubierto (by omega : 2≤primero d-1) p (previo d)
  exact CodexBAvocetasUnOrigenPorCadaVerticeNuevo.fuera v (mono (by omega : primero d-1≤primero d) (c _ v.1 (by omega) d))

theorem exacta (p : 0<d) :
    primero d<abierto d ↔ Repite d (primero d) := (separa p).trans (detecta p)

end CodexBAvocetasLaRepeticionQueSeparaLosDosIndices
#print axioms CodexBAvocetasLaRepeticionQueSeparaLosDosIndices.separa
#print axioms CodexBAvocetasLaRepeticionQueSeparaLosDosIndices.existe
#print axioms CodexBAvocetasLaRepeticionQueSeparaLosDosIndices.detecta
#print axioms CodexBAvocetasLaRepeticionQueSeparaLosDosIndices.exacta
