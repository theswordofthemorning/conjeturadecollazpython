import CodexBAvocetasCompararLosDosRecuentosConLaMismaPotencia

/- Codex B · R1728 · Avocetas. Para s < 9ω ≤ s+1 tanto la franja abierta como la cerrada de anchura ω tienen orden exacto de grado s. -/
namespace CodexBAvocetasElGradoExactoDeCadaFranjaDePerdidaFija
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
open CodexBAvocetasUnaFranjaQueHacePosiblesTodosLosGrados (Umbral ajusta acota)
open CodexBAvocetasCompararLosDosRecuentosConLaMismaPotencia (mayorante superior_grado escala inferior_grado)

theorem exacto_grado (l : (s:ℚ)<9*ω) (u : 9*ω≤(s:ℚ)+1) :
    ∃B : ℕ,0<B ∧ ∀d x,Extrema (d+1) x →
      (d/B).choose s≤(abierta d x ω).card ∧
      (abierta d x ω).card≤(cerrada d x ω).card ∧
      (cerrada d x ω).card≤opciones (d-minimo d) (2*s+1)*4 := by
  obtain ⟨B,t,f⟩ := acota l
  exact ⟨B,t,fun d x h=>⟨f d x h,card_le_card (sube ..),cota_alta h u⟩⟩

theorem entre_potencias (l : (s:ℚ)<9*ω) (u : 9*ω≤(s:ℚ)+1) :
    ∃B : ℕ,0<B ∧ ∀d x,Extrema (d+1) x → 2*s*B≤d →
      (d+1)^s≤escala B s*(abierta d x ω).card ∧
      (abierta d x ω).card≤(cerrada d x ω).card ∧
      (cerrada d x ω).card≤mayorante s*(d+1)^s := by
  obtain ⟨B,t,f⟩ := exacto_grado l u
  refine ⟨B,t,fun d x h z=>?_⟩
  obtain ⟨a,b,c⟩ := f d x h
  exact ⟨(inferior_grado t z).trans (Nat.mul_le_mul_left _ a),b,
    c.trans (superior_grado (by omega) s)⟩

theorem presupuestos (K : ℕ) :
    ∃B : ℕ,0<B ∧ ∀d x,Extrema (d+1) x → 2*(K/2)*B≤d →
      (d+1)^(K/2)≤escala B (K/2)*(economicas d x K).card ∧
      (economicas d x K).card≤mayorante (K/2)*(d+1)^(K/2) := by
  classical
  have p : (2:ℚ)*(↑(K/2:ℕ):ℚ)≤K := by exact_mod_cast (show 2*(K/2)≤K by omega)
  have q : (K:ℚ)≤2*(↑(K/2:ℕ):ℚ)+1 := by exact_mod_cast (show K≤2*(K/2)+1 by omega)
  obtain ⟨B,t,f⟩ := entre_potencias (s:=K/2) (ω:=((K:ℚ)+1)/18)
    (by linarith only [p]) (by linarith only [q])
  refine ⟨B,t,fun d x h z=>?_⟩
  have e : economicas d x K=cerrada d x (((K:ℚ)+1)/18) := by
    ext y
    simp only [economicas,cerrada,mem_filter,le_div_iff₀ (by norm_num : (0:ℚ)<18),
      mul_comm (coste (d+2) x-coste (d+2) y) 18]
  rw [e]
  obtain ⟨a,b,c⟩ := f d x h z
  exact ⟨a.trans (Nat.mul_le_mul_left _ b),c⟩

end CodexBAvocetasElGradoExactoDeCadaFranjaDePerdidaFija
#print axioms CodexBAvocetasElGradoExactoDeCadaFranjaDePerdidaFija.exacto_grado
#print axioms CodexBAvocetasElGradoExactoDeCadaFranjaDePerdidaFija.entre_potencias
#print axioms CodexBAvocetasElGradoExactoDeCadaFranjaDePerdidaFija.presupuestos
