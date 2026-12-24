import CodexBAvocetasSiLosAnterioresYaTienenSocio

/- Codex B · R1474 · Avocetas. El primer ganador mayor que uno se calcula en un intervalo finito. Desde la primera fecha su destino carece de socio menor a cualquier hora. -/
namespace CodexBAvocetasElPrimerGanadorMayorQueUno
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

theorem dos_cierra (p : 0<d) : Completo 2 d :=
  cubierto le_rfl p (fun n a b=>by rw [show n=2 by omega];exact dos p)

theorem hay (d : ℕ) : ∃n,1<n ∧ Vence d n := by
  rcases Nat.eq_zero_or_pos d with h|h
  · subst d;exact ⟨2,by decide,(inicio (by decide : 0<2) le_rfl).2.2.1⟩
  have b := manda (dos_cierra h)
  have a := (CodexBAvocetasElPrimerOrigenTrasElMayorCierre.siguiente d).1
  exact ⟨mayor d+1,by omega,a.2.2.1⟩

open Classical in
noncomputable def primero (d : ℕ) := Nat.find (hay d)

theorem propio (d : ℕ) : 1<primero d ∧ Vence d (primero d) := by
  classical
  exact Nat.find_spec (hay d)

theorem manda (p : 1<n) (h : Vence d n) : primero d≤n := by
  classical
  exact Nat.find_min' (hay d) ⟨p,h⟩

theorem previo (d : ℕ) : Resuelto (primero d-1) d := by
  intro n p l v
  have a := manda p v
  omega

theorem solo (p : 0<d) : Solo d (primero d) :=
  acorta p (propio d).1 (previo d) (propio d).2

theorem hasta (p : 0<d) : primero d≤mayor d+1 := by
  have b := CodexBAvocetasElMayorExtremoQueCierra.manda (dos_cierra p)
  exact manda (by omega) (CodexBAvocetasElPrimerOrigenTrasElMayorCierre.siguiente d).1.2.2.1

theorem sube (h : j≤d) : primero j≤primero d :=
  manda (propio d).1 (precede (propio d).2 h)

end CodexBAvocetasElPrimerGanadorMayorQueUno
#print axioms CodexBAvocetasElPrimerGanadorMayorQueUno.dos_cierra
#print axioms CodexBAvocetasElPrimerGanadorMayorQueUno.hay
#print axioms CodexBAvocetasElPrimerGanadorMayorQueUno.propio
#print axioms CodexBAvocetasElPrimerGanadorMayorQueUno.manda
#print axioms CodexBAvocetasElPrimerGanadorMayorQueUno.previo
#print axioms CodexBAvocetasElPrimerGanadorMayorQueUno.solo
#print axioms CodexBAvocetasElPrimerGanadorMayorQueUno.hasta
#print axioms CodexBAvocetasElPrimerGanadorMayorQueUno.sube
