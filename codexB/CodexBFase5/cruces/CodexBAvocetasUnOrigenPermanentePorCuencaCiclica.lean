import CodexBAvocetasCuandoUnaLlegadaSeAdelanta

/- Codex B · R1422 · Avocetas. En una clase con repetición el mínimo ordinario es el único origen que gana en todos los plazos. -/
namespace CodexBAvocetasUnOrigenPermanentePorCuencaCiclica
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
open CodexBAvocetasCuandoUnaLlegadaSeAdelanta (un_paso temprano repite dos)

theorem otra (t : ¬Libre n) (a : Identicos x n) : ¬Libre x :=
  fun v=>t (CodexBAvocetasCompararDosCoordenadasPorUnaLlegada.hereda v (identicos_symm a))

theorem vuelve (t : ¬Libre x) (k : ℕ) : Alcanza (iterar k x) x := by
  induction k with
  | zero => rw [iterar];exact refl x
  | succ k ih =>
    rw [CodexBAvocetasElSumandoDeLaColumna.ultimo]
    exact encadena ((repite _).mpr (otra t (identicos_symm (visita x k)))) ih

theorem cuenca (h : ¬Libre n) (a : Identicos x n) : Alcanza n x := by
  obtain ⟨k,d,e⟩ := (shortcut ..).mp a
  have t := vuelve (otra h a) k
  rw [e] at t
  exact encadena ⟨d,0,Nat.zero_le _,by rw [iterar]⟩ t

theorem unico (h : ¬Libre n) (a : Identicos x n) (t : Fondo x) :
    x=minimo n := by
  refine le_antisymm ?_ (acota (cuenca h a))
  have b := identicos_trans (misma_clase (visita_min n)) (identicos_symm a)
  exact (caracteriza x).mp t _ (cuenca (otra h a) b)

theorem caracter (h : ¬Libre n) : Fondo n ↔ ∀x, Identicos x n → n≤x :=
  ⟨fun a x t=>(caracteriza n).mp a x (cuenca h t),
    fun v=>(caracteriza n).mpr fun x t=>v x (misma_clase t)⟩

end CodexBAvocetasUnOrigenPermanentePorCuencaCiclica
#print axioms CodexBAvocetasUnOrigenPermanentePorCuencaCiclica.otra
#print axioms CodexBAvocetasUnOrigenPermanentePorCuencaCiclica.vuelve
#print axioms CodexBAvocetasUnOrigenPermanentePorCuencaCiclica.cuenca
#print axioms CodexBAvocetasUnOrigenPermanentePorCuencaCiclica.unico
#print axioms CodexBAvocetasUnOrigenPermanentePorCuencaCiclica.caracter
