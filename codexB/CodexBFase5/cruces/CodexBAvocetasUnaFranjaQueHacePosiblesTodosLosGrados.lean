import CodexBAvocetasUnRestoDistintoPorCadaSubconjuntoDePrecioBajo

/- Codex B · R1726 · Avocetas. Cuando s es estrictamente menor que nueve veces la pérdida, hay un umbral racional uniforme para hacer s cambios en posiciones independientes. -/
namespace CodexBAvocetasUnaFranjaQueHacePosiblesTodosLosGrados
open Salidas (T iterar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa)
open CodexBAvocetasElRitmoDeLasSegundasClases (no_juntas uno)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza decide_pesos)
open CodexBAvocetasLaPerdidaExactaDeUnCambio (diferencia salto todas)
open CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK (opciones)
open CodexBAvocetasCuantasClasesHayAUnaDistanciaFijaDelMaximo (economicas frontera)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho superior)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo)
open CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque (por_debajo exacto)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {S U : Finset ℕ} {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasCambiarCualquierConjuntoDePausasInteriores (Admisible marca perfil desplaza posible)
open CodexBAvocetasDosListasDeCambiosDanRestosDistintos (Cambios crea previa identifica)
open CodexBAvocetasElPrecioDeVariosCambiosEsLaSumaDeSusPrecios (por_marca ultima aditiva)
open CodexBAvocetasEnCadaPosicionDeFaseBajaSePuedeHacerUnCambio (lugares pausa_corta elegible cota_suma)
open CodexBAvocetasCadaBloqueCompletoAportaUnaPosicionDistinta (cuenta_bloques cuenta_lugares)
open CodexBAvocetasDosCortesConLaMismaCotaSuperior (abierta cerrada sube cota_alta)
open CodexBAvocetasUnRestoDistintoPorCadaSubconjuntoDePrecioBajo (elige cuenta_subconjuntos inferior)

def Umbral (s : ℕ) (ω β : ℚ) := 1/3<β ∧ β≤1/2 ∧ (s:ℚ)*β/3<ω

theorem ajusta (h : (s:ℚ)<9*ω) : ∃β,Umbral s ω β := by
  let t := (9*ω-s)/((s:ℚ)+1)
  have f : 0<t := div_pos (sub_pos.mpr h) (by positivity)
  have g : (s:ℚ)*t<9*ω-s := by
    have p : ((s:ℚ)+1)*t=9*ω-s := by
      unfold t
      rw [mul_div_cancel₀ _ (by positivity)]
    linarith only [p,f]
  refine ⟨(1+min t (1/2))/3,?_,?_,?_⟩
  · linarith only [lt_min f (by norm_num : (0:ℚ)<1/2)]
  · linarith only [min_le_right t (1/2)]
  have v := mul_le_mul_of_nonneg_left (min_le_left t (1/2)) (Nat.cast_nonneg (α:=ℚ) s)
  linarith only [g,v]

theorem acota (h : (s:ℚ)<9*ω) :
    ∃B : ℕ,0<B ∧ ∀d x,Extrema (d+1) x → (d/B).choose s≤(abierta d x ω).card := by
  obtain ⟨β,l,u,v⟩ := ajusta h
  have t : Intervalo (1/3) β := ⟨le_rfl,l,by linarith only [u]⟩
  obtain ⟨a,r,b,p,z⟩ := superior t
  obtain ⟨i,_,q,_⟩ := por_debajo t z 0
  exact ⟨techo (1/3) β a r b p,by omega,fun _ _ f=>inferior f u v t z⟩

end CodexBAvocetasUnaFranjaQueHacePosiblesTodosLosGrados
#print axioms CodexBAvocetasUnaFranjaQueHacePosiblesTodosLosGrados.ajusta
#print axioms CodexBAvocetasUnaFranjaQueHacePosiblesTodosLosGrados.acota
