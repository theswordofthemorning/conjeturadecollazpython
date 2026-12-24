import CodexBAvocetasElCardinalYaBasta

/- Codex B · R1442 · Avocetas. Dentro de un intervalo gana la primera fecha de llegada y, en empate, el origen menor. El ganador conserva todos los prefijos. -/
namespace CodexBAvocetasQuienEstrenaUnVertice
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza misma_clase positiva_x)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo visita)
open IgualdadIdentitaria (Identicos identicos_refl identicos_symm identicos_trans Collatz)
open CodexBIdentidad (shortcut)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo)
open CodexBAvocetasElMinimoEnteroDeLasLlegadas (minimo visita_min acota)
open CodexBAvocetasCuandoUnaLlegadaSeAdelanta (temprano)
open CodexBAvocetasUnOrigenPermanentePorCuencaCiclica (otra)
open CodexBAvocetasElSiguienteDeUnaClase (siguiente llega fondo tras exacto fijo)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasUnIntervaloDeTresMediosSinGanadores (fin Franja Copia cubre agota)
open CodexBAvocetasElRecintoDeUnaFranja (recinto zona bajo visita_corta)
open CodexBAvocetasLasCopiasPierdenEnLaPrimeraVuelta (Repite)
open CodexBAvocetasElPasoAnteriorALaVuelta (Hasta)
open CodexBAvocetasElTestDeUnaVueltaComun (bases una)
open CodexBAvocetasElCardinalYaBasta (cerrado)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

def Nuevo (L d n : ℕ) :=
  0<n ∧ n≤L ∧ Vence d n ∧ ∀x, 0<x → x≤L → ∀k<d, iterar k x≠iterar d n

theorem prefijo (a : Nuevo L d n) (l : j≤d) : Nuevo L j n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨a.1,a.2.1,precede a.2.2.1 l,?_⟩
  intro x p b k u e
  exact a.2.2.2 x p b (k+s) (by omega) (by rw [sumar,sumar j s,e])

theorem unico (a : Nuevo L d n) (b : Nuevo L d x) (e : iterar d n=iterar d x) :
    n=x :=
  (a.2.2.1 d le_rfl _ e.symm).antisymm (b.2.2.1 d le_rfl _ e)

theorem inicio (p : 0<n) (b : n≤L) : Nuevo L 0 n := by
  refine ⟨p,b,?_,fun _ _ _ _ l=>False.elim (by omega)⟩
  intro k l x e
  rw [show k=0 by omega,iterar,iterar] at e
  omega

theorem sale (a : Nuevo L d n) (q : 0<d) : L<T n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
  by_contra! h
  have v := a.1
  exact a.2.2.2 _ (by rw [T];split <;> omega) h k (Nat.lt_succ_self k)
    (by rw [iterar])

theorem impar (a : Nuevo L d n) (q : 0<d) : n%2=1 ∧ 2*L<3*n+1 := by
  have z := sale a q
  have l := a.2.1
  rw [T] at z
  split at z <;> omega

theorem alto (a : Nuevo (fin M) d n) (q : 0<d) : M<n :=
  lt_of_not_ge fun h=>(sale a q).not_ge (bajo h)

end CodexBAvocetasQuienEstrenaUnVertice
#print axioms CodexBAvocetasQuienEstrenaUnVertice.prefijo
#print axioms CodexBAvocetasQuienEstrenaUnVertice.unico
#print axioms CodexBAvocetasQuienEstrenaUnVertice.inicio
#print axioms CodexBAvocetasQuienEstrenaUnVertice.sale
#print axioms CodexBAvocetasQuienEstrenaUnVertice.impar
#print axioms CodexBAvocetasQuienEstrenaUnVertice.alto
