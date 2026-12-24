import CodexBAvocetasUnaSolaColumnaPorCadaCiclo

/- Codex B · R1427 · Avocetas. El test conjunto de la franja superior y la periodicidad inferior es equivalente a Collatz. -/
namespace CodexBAvocetasUnIntervaloDeTresMediosSinGanadores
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

def fin (M : ℕ) := (3*M+1)/2

def Franja (M d : ℕ) := ∀n, M<n → n≤fin M → ¬Vence d n

def Copia (M d : ℕ) := ∀n, 1<n → n≤M → Vence d n → Vence d (n+2^d)

theorem cubre (M : ℕ) : M≤fin M := by rw [fin];omega

theorem corta (a : Franja M d) (l : n≤M) : ¬Libre n := by
  intro v
  obtain ⟨x,p,u,t,_⟩ := barrera v l d
  exact a x p (by rw [fin];omega) t

theorem agota (h : Collatz) (M : ℕ) : ∃D, ∀d≥D, ∀n≤M, 1<n → ¬Vence d n := by
  obtain ⟨D,a⟩ := uniforme M
  exact ⟨D,fun d t n l p v=>fuerza p ((a d t n l).1.mp v) (h n (by omega))⟩

theorem criterio : Collatz ↔ ∀N,∃M≥N,∃d≥N, Franja M d ∧ Copia M d := by
  constructor
  · intro h N
    obtain ⟨D,a⟩ := agota h (fin (N+1))
    have c := a (D+N) (by omega)
    have l := cubre (N+1)
    exact ⟨N+1,by omega,D+N,by omega,fun n b u=>c n u (by omega),
      fun n p b t=>False.elim (c n (b.trans l) p t)⟩
  intro h n p
  by_contra t
  obtain ⟨M,l,d,_,a,_⟩ := h n
  obtain ⟨x,b,_,D,r⟩ := ciclos.mp ⟨n,p,corta a l,t⟩
  obtain ⟨R,f,k,g,_,q⟩ := h (max x D)
  have v := r k (by omega)
  exact v.2 1 (by decide) (by rw [mul_one];exact q x b (by omega) v.1)

end CodexBAvocetasUnIntervaloDeTresMediosSinGanadores
#print axioms CodexBAvocetasUnIntervaloDeTresMediosSinGanadores.cubre
#print axioms CodexBAvocetasUnIntervaloDeTresMediosSinGanadores.corta
#print axioms CodexBAvocetasUnIntervaloDeTresMediosSinGanadores.agota
#print axioms CodexBAvocetasUnIntervaloDeTresMediosSinGanadores.criterio
