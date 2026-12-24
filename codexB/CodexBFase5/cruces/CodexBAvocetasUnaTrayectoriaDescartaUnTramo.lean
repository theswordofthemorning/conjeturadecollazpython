import CodexBAvocetasLeerElTopeAlReves

/- Codex B · R1471 · Avocetas. Una sola salida sin antecesor suficientemente bajo mantiene abiertos todos los intervalos de un tramo, también en los cortes anteriores. -/
namespace CodexBAvocetasUnaTrayectoriaDescartaUnTramo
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

theorem tramo_abierto (p : 0<n) (l : n≤L) (h : L≤B)
    (a : B<retro d (iterar (d+1) n)) (u : j≤d+1) : ¬Completo L j := by
  intro t
  have r := (todos ..).mp (futuro t u) _ p l
  rw [tope,exacto,←show iterar (d+1) n=iterar d (T n) by rw [iterar]] at r
  exact a.not_ge (r.trans h)

theorem inverso (h : ¬Completo L (d+1)) :
    ∃n,0<n ∧ n≤L ∧ L<retro d (iterar (d+1) n) := by
  rw [todos] at h
  push Not at h
  obtain ⟨n,p,l,a⟩ := h
  exact ⟨n,p,l,by rw [iterar,←exacto];exact a⟩

theorem puente (p : 4≤d+1) (t : j≤d+1)
    (h : ∀L,A≤L → L+1<2^(d+1) →
      ∃n B,0<n ∧ n≤L ∧ L≤B ∧ B<retro d (iterar (d+1) n)) :
    mayor j<A := by
  have z := CodexBAvocetasLaColumnaQueImpideCerrar.cota p (futuro (logrado j) t)
  by_contra! v
  obtain ⟨n,B,b,l,u,a⟩ := h _ v z
  exact tramo_abierto b l u a t (logrado j)

end CodexBAvocetasUnaTrayectoriaDescartaUnTramo
#print axioms CodexBAvocetasUnaTrayectoriaDescartaUnTramo.tramo_abierto
#print axioms CodexBAvocetasUnaTrayectoriaDescartaUnTramo.inverso
#print axioms CodexBAvocetasUnaTrayectoriaDescartaUnTramo.puente
