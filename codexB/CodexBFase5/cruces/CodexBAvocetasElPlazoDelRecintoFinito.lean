import CodexBAvocetasLaUltimaFechaNoAnadeVertices

/- Codex B · R1430 · Avocetas. En una órbita encerrada toda visita aparece antes del tamaño del recinto y toda cola repite dentro de ese mismo plazo. -/
namespace CodexBAvocetasElPlazoDelRecintoFinito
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

theorem pareja_fecha {S : Finset ℕ} (h : ∀j,iterar j n∈S) (b : S.card≤N) :
    ∃i j, i<j ∧ j≤N ∧ iterar i n=iterar j n := by
  have v : S.card<(range (N+1)).card := by rw [card_range];omega
  obtain ⟨i,e,j,u,t,g⟩ := exists_ne_map_eq_of_card_lt_of_maps_to v
    (f:=fun m=>iterar m n) (fun m _=>h m)
  rw [mem_range] at e u
  rcases lt_or_gt_of_ne t with q|q
  · exact ⟨i,j,q,by omega,g⟩
  exact ⟨j,i,q,by omega,g.symm⟩

theorem recorta (g : iterar i n=iterar j n) (b : j≤t) :
    iterar t n=iterar (i+(t-j)) n := by
  conv_lhs => rw [←Nat.add_sub_of_le b,sumar]
  rw [sumar i,g]

theorem corta_fecha {S : Finset ℕ} (h : ∀j, iterar j n∈S) (b : S.card≤N) (t : ℕ) :
    ∃k<N, iterar k n=iterar t n := by
  obtain ⟨i,j,l,u,g⟩ := pareja_fecha h b
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases lt_or_ge t N with p|p
    · exact ⟨t,p,rfl⟩
    obtain ⟨k,a,f⟩ := ih (i+(t-j)) (by omega)
    exact ⟨k,a,f.trans (recorta g (u.trans p)).symm⟩

theorem con_base {S : Finset ℕ} (h : ∀j, iterar j n∈S) (b : S.card≤N) (r t : ℕ) :
    ∃k<N, iterar (r+k) n=iterar (r+t) n := by
  have v : ∀j, iterar j (iterar r n)∈S := by
    intro j;rw [←sumar];exact h _
  obtain ⟨k,p,a⟩ := corta_fecha v b t
  exact ⟨k,p,by rw [sumar,sumar r t,a]⟩

end CodexBAvocetasElPlazoDelRecintoFinito
#print axioms CodexBAvocetasElPlazoDelRecintoFinito.pareja_fecha
#print axioms CodexBAvocetasElPlazoDelRecintoFinito.recorta
#print axioms CodexBAvocetasElPlazoDelRecintoFinito.corta_fecha
#print axioms CodexBAvocetasElPlazoDelRecintoFinito.con_base
