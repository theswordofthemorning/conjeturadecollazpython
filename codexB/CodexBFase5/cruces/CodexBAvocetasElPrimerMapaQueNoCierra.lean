import CodexBAvocetasElPrimerGanadorYElPrimerFallo

/- Codex B · R1476 · Avocetas. El primer extremo desde dos que todavía deja abierto el mapa es no decreciente. Nunca queda por debajo del primer ganador. -/
namespace CodexBAvocetasElPrimerMapaQueNoCierra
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

theorem hay (d : ℕ) : ∃L, 2≤L ∧ ¬Completo L d :=
  ⟨mayor d+2,by omega,fun h=>by have := manda h;omega⟩

open Classical in
noncomputable def abierto (d : ℕ) := Nat.find (hay d)

theorem falta (d : ℕ) : 2≤abierto d ∧ ¬Completo (abierto d) d := by
  classical
  exact Nat.find_spec (hay d)

theorem manda (l : 2≤L) (h : ¬Completo L d) : abierto d≤L := by
  classical
  exact Nat.find_min' (hay d) ⟨l,h⟩

theorem antes (l : 2≤L) (q : L<abierto d) : Completo L d :=
  Classical.byContradiction fun h=>q.not_ge (manda l h)

theorem sube (l : j≤d) : abierto j≤abierto d :=
  manda (falta d).1 fun h=>(falta d).2 (futuro h l)

theorem orden (p : 0<d) : primero d≤abierto d ∧ abierto d≤mayor d+1 := by
  have q := CodexBAvocetasElMayorExtremoQueCierra.manda (CodexBAvocetasElPrimerGanadorMayorQueUno.dos_cierra p)
  refine ⟨le_of_not_gt ?_,manda (by omega) ?_⟩
  · intro h
    exact (falta d).2 (cubierto (falta d).1 p ((base ..).mpr h))
  intro h
  exact Nat.not_succ_le_self _ (CodexBAvocetasElMayorExtremoQueCierra.manda h)

end CodexBAvocetasElPrimerMapaQueNoCierra
#print axioms CodexBAvocetasElPrimerMapaQueNoCierra.hay
#print axioms CodexBAvocetasElPrimerMapaQueNoCierra.falta
#print axioms CodexBAvocetasElPrimerMapaQueNoCierra.manda
#print axioms CodexBAvocetasElPrimerMapaQueNoCierra.antes
#print axioms CodexBAvocetasElPrimerMapaQueNoCierra.sube
#print axioms CodexBAvocetasElPrimerMapaQueNoCierra.orden
