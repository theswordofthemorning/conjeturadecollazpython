import CodexBAvocetasUnaTrayectoriaDescartaUnTramo

/- Codex B · R1472 · Avocetas. El origen que sigue al mayor cierre aporta una visita nueva a fecha d incluso frente a todas las visitas futuras de sus predecesores. -/
namespace CodexBAvocetasElPrimerOrigenTrasElMayorCierre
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

def Solo (d n : ℕ) := ∀x,x<n → ∀k,iterar k x≠iterar d n

theorem positivo (p : 0<n) (e : iterar k x=iterar d n) : 0<x := by
  by_contra! h
  have z : ∀j,iterar j 0=0 := by
    intro j
    induction j with
    | zero => rw [iterar]
    | succ j ih => rw [ultimo,ih,T];decide
  rw [show x=0 by omega,z] at e
  exact (BasesPadres.positivo d n p).ne e

theorem gana (a : Solo d n) : Vence d n :=
  fun k _ x e=>le_of_not_gt fun b=>a x b k e

theorem anterior (h : Solo d n) (l : j≤d) : Solo j n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  intro x a k e
  exact h x a (k+s) (by rw [sumar,sumar j s,e])

theorem previa (a : Completo L d) (h : ¬Completo (L+1) d) : Nuevo (L+1) d (L+1) := by
  rw [criterio,eq_empty_iff_forall_notMem] at h
  push Not at h
  obtain ⟨n,g⟩ := h
  have v := miembro.mp g
  rcases eq_or_lt_of_le v.2.1 with e|e
  · exact e ▸ v
  have u := a _ v.1 (by omega) d
  exact False.elim (CodexBAvocetasUnOrigenPorCadaVerticeNuevo.fuera v (mono (Nat.le_succ L) u))

theorem aislado (a : Completo L d) (v : Nuevo (L+1) d (L+1)) : Solo d (L+1) := by
  intro x p k e
  have r := positivo (Nat.succ_pos L) e
  have t := a _ r (by omega) k
  rw [e] at t
  exact CodexBAvocetasUnOrigenPorCadaVerticeNuevo.fuera v (mono (Nat.le_succ L) t)

theorem siguiente (d : ℕ) :
    Nuevo (mayor d+1) d (mayor d+1) ∧ Solo d (mayor d+1) := by
  have a := previa (logrado d) (fun h=>(Nat.not_succ_le_self _) (manda h))
  exact ⟨a,aislado (logrado d) a⟩

end CodexBAvocetasElPrimerOrigenTrasElMayorCierre
#print axioms CodexBAvocetasElPrimerOrigenTrasElMayorCierre.positivo
#print axioms CodexBAvocetasElPrimerOrigenTrasElMayorCierre.gana
#print axioms CodexBAvocetasElPrimerOrigenTrasElMayorCierre.anterior
#print axioms CodexBAvocetasElPrimerOrigenTrasElMayorCierre.previa
#print axioms CodexBAvocetasElPrimerOrigenTrasElMayorCierre.aislado
#print axioms CodexBAvocetasElPrimerOrigenTrasElMayorCierre.siguiente
