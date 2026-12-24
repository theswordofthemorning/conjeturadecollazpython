import CodexBAvocetasUnaFranjaQueHacePosiblesTodosLosGrados

/- Codex B · R1727 · Avocetas. Las combinaciones de posiciones y la cota de los dos conjuntos tienen la misma potencia principal con constantes explícitas. -/
namespace CodexBAvocetasCompararLosDosRecuentosConLaMismaPotencia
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

def mayorante (s : ℕ) := (s+1)*2^(2*s+1)*4

theorem superior_grado (l : P≤d+1) (s : ℕ) :
    opciones P (2*s+1)*4≤mayorante s*(d+1)^s := by
  have e : (2*s+1)/2=s := by omega
  unfold opciones mayorante
  rw [e]
  have paso (i : ℕ) (t : i∈range (s+1)) :
      P.choose i*(2*s+1-i).choose i≤(d+1)^s*2^(2*s+1) := by
    have z := mem_range.mp t
    apply Nat.mul_le_mul
    · exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left l _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    exact (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have f := sum_le_card_nsmul _ _ _ paso
  rw [card_range,smul_eq_mul] at f
  exact (Nat.mul_le_mul_right 4 f).trans (le_of_eq (by ring))

def escala (B s : ℕ) := (2*B)^s*s.factorial

theorem inferior_grado (u : 0<B) (h : 2*s*B≤d) :
    (d+1)^s≤escala B s*(d/B).choose s := by
  have e := (Nat.le_div_iff_mul_le u).mpr h
  have f : d<(d/B+1)*B := (Nat.div_lt_iff_lt_mul u).mp (Nat.lt_succ_self _)
  have p : d+1≤2*B*(d/B+1-s) := by
    have t : d/B+1≤2*(d/B+1-s) := by omega
    exact (show d+1≤_ from f).trans
      ((Nat.mul_le_mul_right B t).trans (le_of_eq (by ring)))
  unfold escala
  rw [mul_assoc,←Nat.descFactorial_eq_factorial_mul_choose]
  have g := Nat.pow_le_pow_left p s
  rw [mul_pow] at g
  exact g.trans (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..))

end CodexBAvocetasCompararLosDosRecuentosConLaMismaPotencia
#print axioms CodexBAvocetasCompararLosDosRecuentosConLaMismaPotencia.superior_grado
#print axioms CodexBAvocetasCompararLosDosRecuentosConLaMismaPotencia.inferior_grado
