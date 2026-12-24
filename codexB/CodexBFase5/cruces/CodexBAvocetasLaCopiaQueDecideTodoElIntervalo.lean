import CodexBAvocetasLaPruebaFinitaDeLaExcepcion

/- Codex B · R1433 · Avocetas. La repetición a una fecha explícita decide la llegada al uno en la base y la franja. -/
namespace CodexBAvocetasLaCopiaQueDecideTodoElIntervalo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence todas precede no_baja)
open CodexBAvocetasElUmbralDeLasCopiasAltas (estable)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza refl misma_clase encadena positiva_x)
open CodexBAvocetasElIndiceQueNuncaSeDescarta (Permanente)
open CodexBAvocetasUnaRepeticionDescartaLaRama (inyectiva)
open CodexBAvocetasRamasDeCerosYOrbitasInyectivas (fuga dual)
open CodexBAvocetasUnaFugaDariaInfinitasRamas (sin_tope techo)
open CodexBAvocetasLaFilaDeUnRecord (visita pareja transfiere)
open IgualdadIdentitaria (Identicos identicos_refl identicos_symm identicos_trans LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnaColumnaDesdeSuPrimeraPerdida (levanta doble pierde)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo origen altas uniforme)
open CodexBAvocetasElMinimoEnteroDeLasLlegadas (fuerza)
open CodexBAvocetasUnaFugaTocariaCadaIntervalo (intervalo barrera)
open CodexBAvocetasLaExcepcionQueNoSeVa (Excepcion persiste copia ciclica)
open CodexBAvocetasUnaSolaColumnaPorCadaCiclo (ciclos en_clase)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo)
open CodexBAvocetasCuandoElRecordBastaParaElIntervalo (necesaria)
open CodexBAvocetasUnIntervaloDeTresMediosSinGanadores (fin Franja Copia cubre corta agota)
open CodexBAvocetasElRecintoDeUnaFranja (recinto cantidad zona bajo visita_corta)
open CodexBAvocetasLaUltimaFechaNoAnadeVertices (terminal estable todas_dentro)
open CodexBAvocetasElPlazoDelRecintoFinito (pareja_fecha corta_fecha con_base)
open CodexBAvocetasEnDosPlazosSeReconoceLaClase (adelanta comprueba)
open CodexBAvocetasLaPruebaFinitaDeLaExcepcion (clase falla altas_pierden permanente)

theorem exacta (a : 0<d) (h : Franja M d) (b : (recinto M d).card≤N) :
    Intervalo (fin M+1) ↔ Copia M (N+N) := by
  constructor
  · intro t n p l v
    have w := (permanente a h (by omega : 0<n) (l.trans (cubre M)) b).mp v
    have r := fuerza p ((persiste _).mp w).1
    exact False.elim (r (t n (by omega) (Nat.lt_succ_of_le (l.trans (cubre M)))))
  intro t n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p l
    by_cases u : n=1
    · exact (llega_a_1_iff _).mpr (by rw [u];exact identicos_refl 1)
    by_contra g
    have z := necesaria p g (fun y c e=>ih y c e (c.trans l))
    rcases le_or_gt n M with r|r
    · have v := t n (by omega) r (z _)
      exact altas_pierden a h p (by omega) b (by decide : 0<1) (by rwa [mul_one])
    exact h n r (by omega) (z d)

theorem sin_copias (a : 0<d) (h : Franja M d) (b : (recinto M d).card≤N) :
    Intervalo (fin M+1) ↔ ∀n, 1<n → n≤M → ¬Vence (N+N) n := by
  rw [exacta a h b]
  refine ⟨fun t n p l v=>?_,fun t n p l v=>False.elim (t _ p l v)⟩
  have q := t n p l v
  exact altas_pierden a h (by omega : 0<n) (l.trans (cubre _)) b
    (by decide : 0<1) (by rwa [mul_one])

end CodexBAvocetasLaCopiaQueDecideTodoElIntervalo
#print axioms CodexBAvocetasLaCopiaQueDecideTodoElIntervalo.exacta
#print axioms CodexBAvocetasLaCopiaQueDecideTodoElIntervalo.sin_copias
