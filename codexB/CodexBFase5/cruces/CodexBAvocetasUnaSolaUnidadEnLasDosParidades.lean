import CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos

/- Codex B · R1916 · Avocetas. Con la variable dos veces la visita más uno, cada paso añade la misma unidad antes de dividir por dos. Se comparan dos llegadas por el peso de todos sus sufijos propios. -/
namespace CodexBAvocetasUnaSolaUnidadEnLasDosParidades
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (Record)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (SinAtajo ConAtajo alternativas)
open CodexBAvocetasTodaLaGuiaOUnSoloAtajo (libre toda_copia)
open CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord (congela)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}

def dobla (n : ℕ) := 2*n+1

theorem paridad (n : ℕ) : 2*dobla (T n)=3^(n%2)*dobla n+1 := by
  unfold dobla
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · rw [T,h,ite_eq_left rfl,pow_zero]
    omega
  rw [T,h,ite_eq_right (by decide : (1:ℕ)≠0),pow_one]
  omega

theorem avance (d n : ℕ) : 3^peso d n*dobla n≤2^d*dobla (iterar d n) := by
  induction d generalizing n with
  | zero => simp [peso,iterar]
  | succ d ih =>
    rw [iterar,peso,pow_add,pow_succ,mul_assoc ((2:ℕ)^d)]
    calc
      _ = 3^peso d (T n)*(3^(n%2)*dobla n) := by ring
      _ ≤ 3^peso d (T n)*(2*dobla (T n)) := by
        rw [paridad]
        exact Nat.mul_le_mul_left _ (by omega)
      _ = 2*(3^peso d (T n)*dobla (T n)) := by ring
      _ ≤ 2*(2^d*dobla (iterar d (T n))) := Nat.mul_le_mul_left _ (ih (T n))
      _ = _ := by ring

def ultimo (d i n : ℕ) := iterar (d-i) n
def tramo (d i n : ℕ) := peso i (ultimo d i n)
def valor (d i n : ℕ) := 3^tramo d i n*dobla (ultimo d i n)

theorem cero (d n : ℕ) : valor d 0 n=dobla (iterar d n) := by
  simp [valor,tramo,ultimo,peso]

theorem uno (l : i<d) : T (ultimo d (i+1) n)=ultimo d i n := by
  rw [ultimo,ultimo,show d-i=d-(i+1)+1 by omega,sumar,iterar,iterar]

theorem siguiente (l : i<d) (n : ℕ) :
    valor d (i+1) n+3^tramo d i n=2*valor d i n := by
  have e : tramo d (i+1) n=ultimo d (i+1) n%2+tramo d i n := by
    rw [tramo,peso,uno l,tramo,add_comm]
  rw [valor,e,pow_add,valor,←uno l]
  calc
    _ = 3^tramo d i n*(3^(ultimo d (i+1) n%2)*dobla (ultimo d (i+1) n)+1) := by ring
    _ = _ := by rw [←paridad];ring

theorem orden (e : iterar k x=iterar d n) (t : i≤k) (l : k≤d)
    (h : ∀j< i,tramo k j x≤tramo d j n) : valor d i n≤valor k i x := by
  induction i with
  | zero => rw [cero,cero,e]
  | succ i ih =>
    have a := ih (by omega) (fun _ v=>h _ (by omega))
    have b := siguiente (by omega : i<k) x
    have c := siguiente (by omega : i<d) n
    have u := Nat.pow_le_pow_right (by decide : 0<3) (h i (by omega))
    omega

end CodexBAvocetasUnaSolaUnidadEnLasDosParidades
#print axioms CodexBAvocetasUnaSolaUnidadEnLasDosParidades.paridad
#print axioms CodexBAvocetasUnaSolaUnidadEnLasDosParidades.avance
#print axioms CodexBAvocetasUnaSolaUnidadEnLasDosParidades.cero
#print axioms CodexBAvocetasUnaSolaUnidadEnLasDosParidades.uno
#print axioms CodexBAvocetasUnaSolaUnidadEnLasDosParidades.siguiente
#print axioms CodexBAvocetasUnaSolaUnidadEnLasDosParidades.orden
