import CodexBAvocetasElRecintoDeUnaFranja

/- Codex B · R1429 · Avocetas. Si todo origen alto tiene socio menor en plazo, la última fecha ya pertenece al recinto finito. -/
namespace CodexBAvocetasLaUltimaFechaNoAnadeVertices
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

theorem terminal (a : 0<d) (h : Franja M d) (p : 0<n) (l : n≤fin M) :
    iterar d n∈recinto M d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n M with t|t
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
      rw [iterar]
      exact visita_corta (by rw [T];split <;> omega) (bajo t) (Nat.lt_succ_self _)
    have b := h n t l
    unfold Vence at b
    push Not at b
    obtain ⟨k,u,x,e,v⟩ := b
    have r := positiva_x p ⟨d,k,u,e⟩
    rw [←e]
    rcases eq_or_lt_of_le u with g|g
    · subst k;exact ih x v r (v.le.trans l)
    exact visita_corta r (v.le.trans l) g

theorem estable (a : 0<d) (h : Franja M d) (t : x∈recinto M d) :
    T x∈recinto M d := by
  rcases mem_union.mp t with b|b
  · obtain ⟨p,l⟩ := mem_Icc.mp b
    have u := visita_corta (by rw [T];split <;> omega : 0<T x) (bajo l) a
    rwa [iterar] at u
  obtain ⟨⟨n,j⟩,w,rfl⟩ := mem_image.mp b
  obtain ⟨l,r⟩ := mem_product.mp w
  have q : j<d := mem_range.mp r
  obtain ⟨p,v⟩ := mem_Icc.mp l
  change T (iterar j n)∈recinto M d
  rw [←ultimo]
  rcases eq_or_lt_of_le (show j+1≤d from q) with e|e
  · rw [e]
    exact terminal a h (by omega) v
  exact visita_corta (by omega) v e

theorem todas_dentro (a : 0<d) (h : Franja M d) (p : 0<n) (l : n≤fin M)
    (j : ℕ) : iterar j n∈recinto M d := by
  induction j with
  | zero => exact visita_corta p l a
  | succ j ih => rw [ultimo];exact estable a h ih

end CodexBAvocetasLaUltimaFechaNoAnadeVertices
#print axioms CodexBAvocetasLaUltimaFechaNoAnadeVertices.terminal
#print axioms CodexBAvocetasLaUltimaFechaNoAnadeVertices.estable
#print axioms CodexBAvocetasLaUltimaFechaNoAnadeVertices.todas_dentro
