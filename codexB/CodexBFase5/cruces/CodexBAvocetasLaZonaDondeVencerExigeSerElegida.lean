import CodexBAvocetasElCosteDePerderSinUnSocioMenor

/- Codex B · R1390 · Avocetas. Por encima de un umbral calculable, la ausencia de socio menor obliga a pertenecer al árbol. -/
namespace CodexBAvocetasLaZonaDondeVencerExigeSerElegida
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina producto)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida Menor test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz corta_menor)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence no_baja copia_menor)
open CodexBAvocetasElPrimerIndiceElegido (primero marca menos creciente positivo)
open CodexBAvocetasCuantoTiempoEsperaElPrimerIndice (umbral)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa previa origen)
open CodexBAvocetasLasCopiasAltasSonLasMenores (precede)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin entera)
open CodexBAvocetasCuandoElRecordBastaParaElIntervalo (necesaria)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo transfiere pareja)
open IgualdadIdentitaria (Identicos LlegaA1 llega_a_1_iff Collatz identicos_refl)
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon mayor alcanza queda prueba baja)
open CodexBAvocetasLaVentajaDeUnRivalMasRapido (escala)
open CodexBAvocetasElCosteDePerderSinUnSocioMenor (pequeno)

theorem mayor_que (h : Razon d q) (a : q*peso d n<3*n) (v : Vence d n) :
    Elegida d n := by
  induction d with
  | zero => exact raiz _
  | succ d ih =>
    have l := Nat.le_succ d
    have b : peso d n≤peso (d+1) n := by
      rw [CodexBAvocetasLaFirmaDelSufijo.partes]
      omega
    have t := ih (baja h l) (lt_of_le_of_lt (Nat.mul_le_mul_left _ b) a) (precede v l)
    refine ⟨?_,copia_menor v⟩
    intro k u x e
    exact le_of_not_gt fun g=>a.not_ge (pequeno h (previa t) (v k u x e) u e g)

theorem uniforme (h : Razon d q) (a : q*d<3*n) (v : Vence d n) : Elegida d n :=
  mayor_que h (lt_of_le_of_lt (Nat.mul_le_mul_left q (pocos d n)) a) v

theorem ventana (h : Razon d q) (a : q*d<3*n) (b : n<primero d) :
    ∃k≤d, ∃x<n, iterar k x=iterar d n := by
  by_contra! t
  apply b.not_ge
  apply menos
  apply uniforme h a
  intro k l x e
  exact le_of_not_gt fun g=>t k l x g e

end CodexBAvocetasLaZonaDondeVencerExigeSerElegida
#print axioms CodexBAvocetasLaZonaDondeVencerExigeSerElegida.mayor_que
#print axioms CodexBAvocetasLaZonaDondeVencerExigeSerElegida.uniforme
#print axioms CodexBAvocetasLaZonaDondeVencerExigeSerElegida.ventana
