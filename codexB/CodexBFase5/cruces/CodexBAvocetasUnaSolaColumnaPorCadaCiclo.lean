import CodexBAvocetasLaExcepcionQueNoSeVa

/- Codex B · R1426 · Avocetas. Exactamente una columna de cada clase con repetición conserva para siempre la excepción. -/
namespace CodexBAvocetasUnaSolaColumnaPorCadaCiclo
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
open CodexBAvocetasElSiguienteDeUnaClase (siguiente llega fondo paga tras exacto fijo)
open CodexBAvocetasUnaFugaTocariaCadaIntervalo (intervalo barrera)
open CodexBAvocetasLaExcepcionQueNoSeVa (Excepcion persiste copia ciclica)

theorem en_clase (p : 0<n) (v : ¬Libre n) (h : Identicos x n) :
    Excepcion x ↔ x=minimo n := by
  have a := positiva_x p (cuenca v h)
  rw [ciclica a (otra v h)]
  exact ⟨unico v h,fun e=>by rw [e];exact gana _⟩

theorem una (p : 0<n) (v : ¬Libre n) :
    ∃!x, Identicos x n ∧ Excepcion x := by
  have t := misma_clase (visita_min n)
  exact ⟨_,⟨t,(en_clase p v t).mpr rfl⟩,fun x a=>(en_clase p v a.1).mp a.2⟩

theorem ciclos :
    (∃n, 0<n ∧ ¬Libre n ∧ ¬LlegaA1 n) ↔
    ∃x, 1<x ∧ ¬Libre x ∧ Excepcion x := by
  constructor
  · rintro ⟨n,p,v,t⟩
    have h := misma_clase (visita_min n)
    have u := positiva_x p (visita_min n)
    have a : 1<minimo n := by
      by_contra! l
      apply t
      apply (llega_a_1_iff ..).mpr
      have b := identicos_symm h
      rwa [show minimo n=1 by omega] at b
    exact ⟨_,a,otra v h,(en_clase p v h).mpr rfl⟩
  rintro ⟨x,p,t,h⟩
  exact ⟨x,by omega,t,fuerza p ((persiste _).mp h).1⟩

end CodexBAvocetasUnaSolaColumnaPorCadaCiclo
#print axioms CodexBAvocetasUnaSolaColumnaPorCadaCiclo.en_clase
#print axioms CodexBAvocetasUnaSolaColumnaPorCadaCiclo.una
#print axioms CodexBAvocetasUnaSolaColumnaPorCadaCiclo.ciclos
