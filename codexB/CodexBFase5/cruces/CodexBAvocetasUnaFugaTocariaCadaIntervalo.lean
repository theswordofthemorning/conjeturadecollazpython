import CodexBAvocetasElSiguienteDeUnaClase

/- Codex B · R1424 · Avocetas. Por encima de un origen sin repetición, cada intervalo de M a tres medios de M contiene un ganador permanente de esa misma clase. -/
namespace CodexBAvocetasUnaFugaTocariaCadaIntervalo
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

theorem intervalo (v : Libre n) (l : n≤M) :
    ∃x, M<x ∧ 2*x≤3*M+1 ∧ Fondo x ∧ Identicos x n := by
  classical
  let s := (range (M+1)).filter (fun x=>Fondo x ∧ Identicos x n)
  have mem (x : ℕ) : x∈s ↔ x≤M ∧ Fondo x ∧ Identicos x n := by
    simp only [s,mem_filter,mem_range,Nat.lt_succ_iff]
  have t : s.Nonempty :=
    ⟨_,(mem _).mpr ⟨(acota (refl n)).trans l,gana n,misma_clase (visita_min n)⟩⟩
  let y := s.max' t
  obtain ⟨a,h,b⟩ := (mem y).mp (max'_mem _ _)
  have u := CodexBAvocetasCompararDosCoordenadasPorUnaLlegada.hereda v b
  have r := identicos_trans (misma_clase (llega y)) b
  have q := paga y
  refine ⟨siguiente y,?_,by omega,fondo y,r⟩
  exact lt_of_not_ge fun c=>(tras h u).not_ge
    (le_max' s _ ((mem _).mpr ⟨c,fondo y,r⟩))

theorem barrera (v : Libre n) (l : n≤M) (d : ℕ) :
    ∃x, M<x ∧ 2*x≤3*M+1 ∧ Vence d x ∧ Identicos x n := by
  obtain ⟨x,a,b,h,t⟩ := intervalo v l
  exact ⟨x,a,b,h d,t⟩

end CodexBAvocetasUnaFugaTocariaCadaIntervalo
#print axioms CodexBAvocetasUnaFugaTocariaCadaIntervalo.intervalo
#print axioms CodexBAvocetasUnaFugaTocariaCadaIntervalo.barrera
