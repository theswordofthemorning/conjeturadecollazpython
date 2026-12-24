import CodexBAvocetasElMinimoEnteroDeLasLlegadas

/- Codex B · R1421 · Avocetas. La región de la visita siguiente se obtiene exigiendo que el otro reloj sea estrictamente menor. -/
namespace CodexBAvocetasCuandoUnaLlegadaSeAdelanta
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
open CodexBAvocetasElMinimoEnteroDeLasLlegadas (caracteriza minimo visita_min acota gana propio fuerza)

theorem un_paso (n : ℕ) : Alcanza n (T n) :=
  ⟨1,0,by decide,by rw [iterar,iterar,iterar]⟩

theorem temprano (n x : ℕ) :
    Alcanza (T n) x ↔ ∃d k, k<d ∧ iterar k x=iterar d n := by
  constructor
  · rintro ⟨d,k,l,e⟩
    exact ⟨d+1,k,by omega,by rwa [iterar]⟩
  rintro ⟨d,k,l,e⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  rw [iterar] at e
  exact ⟨j,k,by omega,e⟩

theorem repite (n : ℕ) : Alcanza (T n) n ↔ ¬Libre n := by
  rw [temprano]
  constructor
  · rintro ⟨d,k,l,e⟩ t
    exact l.ne (t e)
  intro h
  by_contra t
  apply h
  intro j k v
  change iterar j n=iterar k n at v
  rcases lt_trichotomy j k with u|u|u
  · exact False.elim (t ⟨k,j,u,v⟩)
  · exact u
  exact False.elim (t ⟨j,k,u,v.symm⟩)

theorem dos (l : x<y) (b : Fondo y) (h : Identicos x y) :
    Alcanza (T x) y := by
  obtain ⟨j,k,e⟩ := (shortcut ..).mp h
  have t : k<j := by
    by_contra! z
    exact l.not_ge ((caracteriza y).mp b x ⟨k,j,z,e⟩)
  exact (temprano ..).mpr ⟨_,_,t,e.symm⟩

end CodexBAvocetasCuandoUnaLlegadaSeAdelanta
#print axioms CodexBAvocetasCuandoUnaLlegadaSeAdelanta.un_paso
#print axioms CodexBAvocetasCuandoUnaLlegadaSeAdelanta.temprano
#print axioms CodexBAvocetasCuandoUnaLlegadaSeAdelanta.repite
#print axioms CodexBAvocetasCuandoUnaLlegadaSeAdelanta.dos
