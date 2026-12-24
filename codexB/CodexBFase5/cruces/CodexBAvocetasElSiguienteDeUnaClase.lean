import CodexBAvocetasUnOrigenPermanentePorCuencaCiclica

/- Codex B · R1423 · Avocetas. En cada clase sin repetición el siguiente origen que gana para siempre cuesta a lo sumo un paso impar. -/
namespace CodexBAvocetasElSiguienteDeUnaClase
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
open CodexBAvocetasUnOrigenPermanentePorCuencaCiclica (otra vuelve cuenca unico caracter)

noncomputable def siguiente (n : ℕ) := minimo (T n)

theorem llega (n : ℕ) : Alcanza n (siguiente n) :=
  encadena (un_paso n) (visita_min _)

theorem fondo (n : ℕ) : Fondo (siguiente n) := gana _

theorem paga (n : ℕ) : 2*siguiente n≤3*n+1 := by
  have a : siguiente n≤T n := acota (refl _)
  have b : 2*T n≤3*n+1 := by rw [T];split <;> omega
  omega

theorem tras (h : Fondo n) (v : Libre n) : n<siguiente n := by
  have a := (caracteriza n).mp h _ (llega n)
  refine lt_of_le_of_ne a ?_
  intro e
  have b : Alcanza (T n) (siguiente n) := visita_min _
  rw [←e] at b
  exact (repite n).mp b v

theorem exacto (l : n<y) (v : Fondo y) (g : Identicos n y) : siguiente n≤y :=
  acota (dos l v g)

theorem fijo (h : Fondo n) : siguiente n=n ↔ ¬Libre n := by
  refine ⟨fun e v=>(tras h v).ne e.symm,?_⟩
  intro t
  exact (acota ((repite n).mpr t)).antisymm ((caracteriza n).mp h _ (llega n))

end CodexBAvocetasElSiguienteDeUnaClase
#print axioms CodexBAvocetasElSiguienteDeUnaClase.llega
#print axioms CodexBAvocetasElSiguienteDeUnaClase.fondo
#print axioms CodexBAvocetasElSiguienteDeUnaClase.paga
#print axioms CodexBAvocetasElSiguienteDeUnaClase.tras
#print axioms CodexBAvocetasElSiguienteDeUnaClase.exacto
#print axioms CodexBAvocetasElSiguienteDeUnaClase.fijo
