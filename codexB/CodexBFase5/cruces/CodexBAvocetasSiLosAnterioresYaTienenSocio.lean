import CodexBAvocetasElPrimerOrigenTrasElMayorCierre

/- Codex B · R1473 · Avocetas. En un intervalo resuelto a plazo común los socios pueden llegar a cualquier fecha. Su primer encuentro siempre se puede adelantar. -/
namespace CodexBAvocetasSiLosAnterioresYaTienenSocio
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

def Resuelto (L d : ℕ) := ∀n,1<n → n≤L → ¬Vence d n

theorem dos (p : 0<d) : ¬Vence d 2 := by
  intro h
  have v := precede h (show 1≤d from p) 0 (by decide) 1
    (by rw [iterar,iterar,iterar,T];decide)
  omega

theorem cubierto (l : 2≤L) (p : 0<d) (a : Resuelto L d) : Completo L d := by
  apply completo
  apply eq_empty_iff_forall_notMem.mpr
  intro n t
  have v := miembro.mp t
  have u := CodexBAvocetasQuienEstrenaUnVertice.sale v p
  have r := v.1
  have w : 1<n := by
    by_contra! e
    rw [show n=1 by omega,show T 1=2 by rw [T];decide] at u
    omega
  exact a _ w v.2.1 v.2.2.1

theorem acorta (p : 0<d) (l : 1<n) (a : Resuelto (n-1) d) (v : Vence d n) :
    Solo d n := by
  by_cases t : n=2
  · subst n;exact False.elim (dos p v)
  have u := cubierto (by omega : 2≤n-1) p a
  intro x b k e
  have r := positivo (by omega : 0<n) e
  obtain ⟨y,_,g,j,z,f⟩ := dentro (u _ r (by omega) k)
  exact (show y<n by omega).not_ge (v j z.le _ (f.trans e))

theorem sincroniza (p : 0<d) :
    Resuelto L d ↔ ∀n,1<n → n≤L → ¬Solo d n := by
  refine ⟨fun h n q l t=>h n q l (CodexBAvocetasElPrimerOrigenTrasElMayorCierre.gana t),?_⟩
  intro h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q l v
    exact h n q l (acorta p q (fun y a b=>ih y (by omega) a (by omega)) v)

end CodexBAvocetasSiLosAnterioresYaTienenSocio
#print axioms CodexBAvocetasSiLosAnterioresYaTienenSocio.dos
#print axioms CodexBAvocetasSiLosAnterioresYaTienenSocio.cubierto
#print axioms CodexBAvocetasSiLosAnterioresYaTienenSocio.acorta
#print axioms CodexBAvocetasSiLosAnterioresYaTienenSocio.sincroniza
