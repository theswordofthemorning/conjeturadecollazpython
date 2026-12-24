import CodexBAvocetasElRitmoDeLasSegundasClases

/- Codex B · R1634 · Avocetas. Una posición que admite un cambio de coste menor que un octavo se detecta en tres pasos. Las posiciones válidas se cuentan con sólo tres pesos. -/
namespace CodexBAvocetasDosPausasSeparadasPorDos
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)
open CodexBAvocetasLasDosDistanciasAlMayorInverso (arriba abajo posterior anterior)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial conjunto)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasSepararDosPalabrasDeParidades (cancela)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo Ras piso limite siguiente una existe)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina final_impar final_cualquiera domina_coste)
open CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo (pesos unico clase traslada)
open CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo (defectos abajo_min un_tercio resta total)
open CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo (balance precio lejos)
open CodexBAvocetasUnaSeparacionFijaEntreElMaximoYLosDemas (hasta separacion)
open CodexBAvocetasElCosteDeLasCuatroTerminaciones (mismo par impar dos_pares par_impar impar_par dos_impares)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa Segunda intervalo bit ultimo)
open CodexBAvocetasLosDosRestosDeLaParteSuperior (Cerca cerca forma brecha previa_segunda caracterizacion)
open CodexBAvocetasUnaSolaSegundaClaseEnCadaPausa (prolonga existe_segunda una_clase distintas dos_lados)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno cantidad separadas tres no_juntas aparece retorno)

def Doble (j : ℕ) := Pausa j ∧ Pausa (j+2)

instance (j : ℕ) : Decidable (Doble j) := inferInstanceAs (Decidable (Pausa j ∧ Pausa (j+2)))

def dobles (h : ℕ) := (range h).filter Doble

theorem triple (j : ℕ) : Doble j ↔ minimo (j+3)=minimo j+1 := by
  have u := separadas j
  have v := separadas (j+1)
  have t := (siguiente (j+2)).1
  have b := (siguiente j).1
  unfold Doble Pausa
  constructor
  · rintro ⟨l,r⟩
    have p := (siguiente (j+1)).2
    simp only [Nat.add_assoc, Nat.reduceAdd] at p v t r
    omega
  intro h
  simp only [Nat.add_assoc, Nat.reduceAdd] at v t ⊢
  omega

theorem valor (h : peso j n=minimo j) :
    Doble j ↔ 8*inversa j n<3 := by
  rw [triple,inversa,h,←mul_div_assoc,div_lt_iff₀ (by positivity)]
  have l := separadas j
  have t := (siguiente (j+2)).1
  constructor
  · intro e
    have g := lt_of_le_of_ne (piso (j+3)) (CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco.distinta (j+2) _)
    rw [e,pow_add,show (2:ℕ)^3=8 by decide,pow_succ' 3,mul_comm (2^j)] at g
    exact_mod_cast g
  intro e
  have p : 2^(j+3)≤3^(minimo j+1) := by
    rw [pow_add,show (2:ℕ)^3=8 by decide,pow_succ' 3,mul_comm (2^j)]
    exact_mod_cast e.le
  have v : minimo (j+3)≤minimo j+1 := Nat.clog_le_of_le_pow p
  simp only [Nat.add_assoc,Nat.reduceAdd] at t
  omega

theorem cuantos (H : ℕ) :
    (dobles H).card+minimo H+minimo (H+1)+minimo (H+2)=2*H+3 := by
  induction H with
  | zero => decide +kernel
  | succ H ih =>
    change (dobles (H+1)).card+minimo (H+1)+minimo (H+2)+minimo (H+3)=2*(H+1)+3
    by_cases h : Doble H
    · have t : H∉dobles H := fun g=>(lt_irrefl H) (mem_range.mp (mem_filter.mp g).1)
      have e : dobles (H+1)=insert H (dobles H) := by
        simp [dobles,range_add_one,filter_insert,h]
      rw [e,card_insert_of_notMem t]
      have g := (triple H).mp h
      omega
    have e : dobles (H+1)=dobles H := by simp [dobles,range_add_one,filter_insert,h]
    rw [e]
    have v := separadas H
    have t : minimo (H+2)≤minimo (H+3) := (siguiente (H+2)).1
    have g := mt (triple H).mpr h
    have u := tres H
    omega

end CodexBAvocetasDosPausasSeparadasPorDos
#print axioms CodexBAvocetasDosPausasSeparadasPorDos.triple
#print axioms CodexBAvocetasDosPausasSeparadasPorDos.valor
#print axioms CodexBAvocetasDosPausasSeparadasPorDos.cuantos
