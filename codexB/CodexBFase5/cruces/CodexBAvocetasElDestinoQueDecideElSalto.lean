import CodexBAvocetasSiElPrimerFalloSeFuga

/- Codex B · R1481 · Avocetas. Para saber si crece el primer ganador basta una prueba de pertenencia en el mapa de los anteriores. -/
namespace CodexBAvocetasElDestinoQueDecideElSalto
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

theorem anterior (p : 0<d) : Completo (primero d-1) d := by
  have a := existe p
  exact cubierto (by omega) p (previo d)

theorem prueba (p : 0<d) (j : ℕ) :
    Vence j (primero d) ↔ iterar j (primero d)∉mapa (primero d-1) d := by
  constructor
  · intro h t
    obtain ⟨x,b,l,k,u,e⟩ := dentro t
    have a := existe p
    rcases le_or_gt k j with c|c
    · have := h k c x e
      omega
    exact (CodexBAvocetasElPrimerOrigenTrasElMayorCierre.anterior (solo p) (by omega : j≤d)) x (by omega) k e
  intro h k _ x e
  by_contra! l
  have a := existe p
  have t := anterior p _ (positivo (by omega : 0<primero d) e) (by omega) k
  exact h (e ▸ t)

theorem salta (p : 0<d) (u : d≤j) :
    primero d<primero j ↔ iterar j (primero d)∈mapa (primero d-1) d := by
  have a : (¬Vence j (primero d)) ↔ iterar j (primero d)∈mapa (primero d-1) d := by
    rw [prueba p,not_not]
  rw [←a]
  constructor
  · intro l v
    exact l.not_ge (CodexBAvocetasElPrimerGanadorMayorQueUno.manda (CodexBAvocetasElPrimerGanadorMayorQueUno.propio _).1 v)
  intro h
  refine lt_of_le_of_ne (sube u) ?_
  intro e
  exact h (by rw [e];exact (CodexBAvocetasElPrimerGanadorMayorQueUno.propio _).2)

end CodexBAvocetasElDestinoQueDecideElSalto
#print axioms CodexBAvocetasElDestinoQueDecideElSalto.anterior
#print axioms CodexBAvocetasElDestinoQueDecideElSalto.prueba
#print axioms CodexBAvocetasElDestinoQueDecideElSalto.salta
