import CodexBAvocetasEnDosPlazosSeReconoceLaClase

/- Codex B · R1432 · Avocetas. El doble del tamaño del recinto identifica las columnas que seguirán siendo excepciones para siempre. -/
namespace CodexBAvocetasLaPruebaFinitaDeLaExcepcion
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

theorem clase (a : 0<d) (h : Franja M d) (p : 0<n) (l : n≤fin M)
    (b : (recinto M d).card≤N) :
    Vence (N+N) n ↔ ∀x,Identicos x n → n≤x :=
  comprueba (todas_dentro a h p l)
    (fun _ u v=>todas_dentro a h u (v.le.trans l)) b p

theorem falla (a : 0<d) (h : Franja M d) (p : 0<n) (l : n≤fin M)
    (b : (recinto M d).card≤N) : ¬Elegida N n := by
  obtain ⟨i,j,t,u,e⟩ := pareja_fecha (todas_dentro a h p l) b
  exact fun v=>CodexBAvocetasUnaRepeticionDescartaLaRama.pierde p t e (hereda v u).1

theorem altas_pierden (a : 0<d) (h : Franja M d) (p : 0<n) (l : n≤fin M)
    (b : (recinto M d).card≤N) (u : 0<x) :
    ¬Vence (N+N) (n+2^(N+N)*x) :=
  pierde (falla a h p l b) le_rfl u

theorem permanente (a : 0<d) (h : Franja M d) (p : 0<n) (l : n≤fin M)
    (b : (recinto M d).card≤N) : Vence (N+N) n ↔ Excepcion n := by
  refine ⟨fun t=>(persiste n).mpr ⟨?_,fun v=>falla a h p l b (v N)⟩,
    fun t=>(persiste _).mp t |>.1 _⟩
  exact fun j k u x e=>(clase a h p l b).mp t x (misma_clase ⟨j,k,u,e⟩)

end CodexBAvocetasLaPruebaFinitaDeLaExcepcion
#print axioms CodexBAvocetasLaPruebaFinitaDeLaExcepcion.clase
#print axioms CodexBAvocetasLaPruebaFinitaDeLaExcepcion.falla
#print axioms CodexBAvocetasLaPruebaFinitaDeLaExcepcion.altas_pierden
#print axioms CodexBAvocetasLaPruebaFinitaDeLaExcepcion.permanente
