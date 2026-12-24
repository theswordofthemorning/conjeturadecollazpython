import CodexBAvocetasUnIntervaloDeTresMediosSinGanadores

/- Codex B · R1428 · Avocetas. Para encerrar todas las visitas basta conservar la base y los prefijos que parten de la franja. -/
namespace CodexBAvocetasElRecintoDeUnaFranja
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

def recinto (M d : ℕ) : Finset ℕ :=
  Icc 1 M ∪ ((Icc (M+1) (fin M)) ×ˢ (range d)).image (fun z=>iterar z.2 z.1)

theorem cantidad (M d : ℕ) :
    (recinto M d).card≤M+(fin M-M)*d := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_left (card_image_le) _).trans
  rw [card_product,card_range,Nat.card_Icc,Nat.card_Icc]
  simp

theorem zona (p : M<n) (l : n≤fin M) (a : j<d) : iterar j n∈recinto M d :=
  mem_union_right _ (mem_image.mpr ⟨(n,j),mem_product.mpr
    ⟨mem_Icc.mpr ⟨p,l⟩,mem_range.mpr a⟩,rfl⟩)

theorem bajo (l : n≤M) : T n≤fin M := by
  rw [fin,T]
  split <;> omega

theorem visita_corta (p : 0<n) (l : n≤fin M) (a : j<d) :
    iterar j n∈recinto M d := by
  induction j generalizing n with
  | zero =>
    rcases le_or_gt n M with b|b
    · rw [iterar]
      exact mem_union_left _ (mem_Icc.mpr ⟨p,b⟩)
    exact zona b l a
  | succ j ih =>
    rcases le_or_gt n M with b|b
    · rw [iterar]
      have v : 0<T n := by rw [T];split <;> omega
      exact ih v (bajo b) (by omega)
    exact zona b l a

end CodexBAvocetasElRecintoDeUnaFranja
#print axioms CodexBAvocetasElRecintoDeUnaFranja.cantidad
#print axioms CodexBAvocetasElRecintoDeUnaFranja.zona
#print axioms CodexBAvocetasElRecintoDeUnaFranja.bajo
#print axioms CodexBAvocetasElRecintoDeUnaFranja.visita_corta
