import CodexBAvocetasElMayorExtremoQueCierra

/- Codex B · R1469 · Avocetas. La fuga equivale a un techo para los mayores cierres. Para Collatz basta la prueba de la copia en cierres máximos arbitrariamente grandes. -/
namespace CodexBAvocetasLaFugaYElMayorCierre
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza misma_clase positiva_x)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo)
open IgualdadIdentitaria (Collatz)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo)
open CodexBAvocetasElMinimoEnteroDeLasLlegadas (minimo visita_min acota)
open CodexBAvocetasElSiguienteDeUnaClase (siguiente)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasUnIntervaloDeTresMediosSinGanadores (fin Franja Copia cubre agota)
open CodexBAvocetasQuienEstrenaUnVertice (Nuevo prefijo unico inicio)
open CodexBAvocetasElMapaAntesDelCorte (mapa esta dentro crece)
open CodexBAvocetasLosEstrenosCuentanElCrecimiento (activos miembro reduce cantidad)
open CodexBAvocetasCerrarSinPedirSocioMenor (Completo sin_activos completo criterio franja)
open CodexBAvocetasLasDosPruebasConCualquierCierre (copia)
open CodexBAvocetasElUltimoFondoEnElIntervalo (Siempre caracter)
open CodexBAvocetasLaListaFinalDeLosEstrenos (finales finalista queda fija)
open CodexBAvocetasLaPendienteEnteraDeCadaMapa (pendiente inferior afin cero sin_fuga)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElPrimerOrigenAlCorte (Llega menor llega cota propio gana desciende limite)
open CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos (tope cabe baja sucesor tramo acorta)
open CodexBAvocetasBastaElPrimerPasoQueSale (Sale todos pocos)
open CodexBAvocetasLosGanadoresDeLaSalida (mejor retrocede alta origen sigue)
open CodexBAvocetasLosDosPredecesoresDeUnaVisita (retro inversa alcanza)
open CodexBAvocetasLasPrimerasImagenesMaximas (maximo antes salida pleno)
open CodexBAvocetasUnaDivisionDespuesDeLaRacha (extra)
open CodexBAvocetasElMayorExtremoQueCierra (futuro mayor logrado manda)

theorem evita (v : Libre n) (p : 0<n) (d : ℕ) : mayor d<n := by
  by_contra! l
  exact (cero.mp (sin_fuga.mp ⟨_,logrado d⟩)) _ p l v

theorem sin_techo :
    (∀n,0<n → ¬Libre n) ↔ ∀N,∃D,∀d≥D,N≤mayor d := by
  constructor
  · intro h N
    obtain ⟨D,a⟩ := sin_fuga.mpr (cero.mpr (fun n p (_ : n≤N)=>h n p))
    exact ⟨D,fun d l=>manda (futuro a l)⟩
  intro t n p v
  obtain ⟨D,h⟩ := t n
  exact (evita v p D).not_ge (h D le_rfl)

theorem global :
    Collatz ↔ ∀R,∃d, R≤mayor d ∧ Copia (mayor d) (mapa (mayor d) d).card := by
  constructor
  · intro h R
    obtain ⟨L,l,d,v,_⟩ := (CodexBAvocetasLasDosPruebasConCualquierCierre.global).mp h R
    exact ⟨d,l.trans (manda (completo v)),(copia (logrado d)).mp (fun n p _=>h n p)⟩
  intro t n p
  obtain ⟨d,l,a⟩ := t n
  exact (copia (logrado d)).mpr a n p (Nat.lt_succ_of_le l)

end CodexBAvocetasLaFugaYElMayorCierre
#print axioms CodexBAvocetasLaFugaYElMayorCierre.evita
#print axioms CodexBAvocetasLaFugaYElMayorCierre.sin_techo
#print axioms CodexBAvocetasLaFugaYElMayorCierre.global
