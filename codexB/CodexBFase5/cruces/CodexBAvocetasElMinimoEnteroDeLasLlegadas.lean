import CodexBAvocetasLaRespuestaFinalDeTodasLasCopias

/- Codex B · R1420 · Avocetas. El mínimo ordinario de la región de llegadas simultáneas o anteriores siempre gana por origen en todos los plazos. -/
namespace CodexBAvocetasElMinimoEnteroDeLasLlegadas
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

theorem caracteriza (n : ℕ) : Fondo n ↔ ∀x,Alcanza n x → n≤x := by
  constructor
  · rintro h x ⟨d,k,t,e⟩
    exact h d k t x e
  exact fun h d k t x e=>h x ⟨d,k,t,e⟩

theorem hay (n : ℕ) : ∃x, Alcanza n x := ⟨n,refl n⟩

open Classical in
noncomputable def minimo (n : ℕ) := Nat.find (hay n)

theorem visita_min (n : ℕ) : Alcanza n (minimo n) := by
  classical
  exact Nat.find_spec (hay n)

theorem acota (h : Alcanza n x) : minimo n≤x := by
  classical
  exact Nat.find_min' (hay n) h

theorem gana (n : ℕ) : Fondo (minimo n) :=
  (caracteriza _).mpr (fun _ h=>acota (encadena (visita_min n) h))

theorem propio (n : ℕ) : Fondo n ↔ minimo n=n :=
  ⟨fun h=>(acota (refl n)).antisymm ((caracteriza n).mp h _ (visita_min n)),
    fun t=>t ▸ gana n⟩

theorem fuerza (p : 1<n) (h : Fondo n) : ¬LlegaA1 n := by
  intro a
  obtain ⟨d,k,e⟩ := (shortcut ..).mp ((llega_a_1_iff _).mp a)
  have b : ∀j, iterar j 1=1 ∨ iterar j 1=2 := by
    intro j
    induction j with
    | zero => exact Or.inl (by rw [iterar])
    | succ j ih =>
      rw [CodexBAvocetasElSumandoDeLaColumna.ultimo]
      rcases ih with u|u
      · exact Or.inr (by rw [u,T];decide)
      exact Or.inl (by rw [u,T];decide)
  rcases b k with u|u
  · have t := no_baja (h d) le_rfl
    omega
  have v : iterar (d+1) n=1 := by
    rw [CodexBAvocetasElSumandoDeLaColumna.ultimo,e,u,T]
    decide
  have t := no_baja (h (d+1)) le_rfl
  omega

end CodexBAvocetasElMinimoEnteroDeLasLlegadas
#print axioms CodexBAvocetasElMinimoEnteroDeLasLlegadas.caracteriza
#print axioms CodexBAvocetasElMinimoEnteroDeLasLlegadas.hay
#print axioms CodexBAvocetasElMinimoEnteroDeLasLlegadas.visita_min
#print axioms CodexBAvocetasElMinimoEnteroDeLasLlegadas.acota
#print axioms CodexBAvocetasElMinimoEnteroDeLasLlegadas.gana
#print axioms CodexBAvocetasElMinimoEnteroDeLasLlegadas.propio
#print axioms CodexBAvocetasElMinimoEnteroDeLasLlegadas.fuerza
