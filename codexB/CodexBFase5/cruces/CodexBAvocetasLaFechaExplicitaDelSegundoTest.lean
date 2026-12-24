import CodexBAvocetasLaCopiaQueDecideTodoElIntervalo

/- Codex B · R1434 · Avocetas. La franja y el test de copias con su segundo plazo calculado son una condición finita por escala equivalente a Collatz. -/
namespace CodexBAvocetasLaFechaExplicitaDelSegundoTest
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
open CodexBAvocetasLaCopiaQueDecideTodoElIntervalo (exacta sin_copias)

def plazo (M d : ℕ) := 2*(M+(fin M-M)*d)

theorem umbral (a : 0<d) (h : Franja M d) :
    Intervalo (fin M+1) ↔ Copia M (plazo M d) := by
  rw [plazo,two_mul]
  exact exacta a h (cantidad ..)

theorem cubierto (a : 0<d) (h : Franja M d) :
    Intervalo (fin M+1) ↔ ∀n,1<n → n≤M → ¬Vence (plazo M d) n := by
  rw [plazo,two_mul]
  exact sin_copias a h (cantidad ..)

theorem global :
    Collatz ↔ ∀R, ∃M≥R, ∃d>0, Franja M d ∧ Copia M (plazo M d) := by
  constructor
  · intro h R
    obtain ⟨D,t⟩ := agota h (fin (R+1))
    have v : Franja (R+1) (D+1) :=
      fun n p l=>t (D+1) (by omega) n l (by omega)
    exact ⟨R+1,by omega,D+1,by omega,v,
      (umbral (by omega) v).mp (fun n p _=>h n p)⟩
  intro h n p
  obtain ⟨M,l,d,a,v,t⟩ := h n
  exact (umbral a v).mpr t n p (Nat.lt_succ_of_le (l.trans (cubre M)))

end CodexBAvocetasLaFechaExplicitaDelSegundoTest
#print axioms CodexBAvocetasLaFechaExplicitaDelSegundoTest.umbral
#print axioms CodexBAvocetasLaFechaExplicitaDelSegundoTest.cubierto
#print axioms CodexBAvocetasLaFechaExplicitaDelSegundoTest.global
