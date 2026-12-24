import CodexBAvocetasElPlazoDelRecintoFinito

/- Codex B · R1431 · Avocetas. Si dos orígenes del recinto son idénticos, el primero puede llegar antes del plazo N al mismo sitio que el segundo entre N y dos N. -/
namespace CodexBAvocetasEnDosPlazosSeReconoceLaClase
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

theorem adelanta {S : Finset ℕ} (h : ∀j, iterar j n∈S)
    (v : ∀j, iterar j x∈S) (b : S.card≤N) (r : Identicos x n) :
    ∃i j, i<N ∧ j<N ∧ iterar i x=iterar (N+j) n := by
  obtain ⟨k,t,e⟩ := (shortcut ..).mp r
  obtain ⟨i,l,a⟩ := corta_fecha v b (k+N)
  obtain ⟨j,u,c⟩ := con_base h b N t
  refine ⟨i,j,l,u,?_⟩
  rw [a,c,add_comm N t,sumar,sumar t N,e]

theorem comprueba {S : Finset ℕ} (h : ∀j, iterar j n∈S)
    (v : ∀x,0<x → x<n → ∀j, iterar j x∈S) (b : S.card≤N) (p : 0<n) :
    Vence (N+N) n ↔ ∀x, Identicos x n → n≤x := by
  constructor
  · intro a x r
    by_contra! l
    have u : 0<x := by
      obtain ⟨k,t,e⟩ := (shortcut ..).mp r
      have t0 : ∀j,iterar j 0=0 := by
        intro j
        induction j with
        | zero => rw [iterar]
        | succ j ih => rw [iterar,show T 0=0 by rw [T];decide,ih]
      by_contra! g
      rw [show x=0 by omega,t0] at e
      exact (BasesPadres.positivo t n p).ne e
    obtain ⟨i,j,c,g,e⟩ := adelanta h (v x u l) b r
    exact l.not_ge (precede a (by omega : N+j≤N+N) i (by omega) x e)
  exact fun a k l x e=>a x (misma_clase ⟨_,_,l,e⟩)

end CodexBAvocetasEnDosPlazosSeReconoceLaClase
#print axioms CodexBAvocetasEnDosPlazosSeReconoceLaClase.adelanta
#print axioms CodexBAvocetasEnDosPlazosSeReconoceLaClase.comprueba
