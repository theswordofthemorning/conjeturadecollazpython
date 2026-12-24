import CodexBAvocetasElConteoEnCadaAltura

/- Codex B · R1084 · Avocetas. Al trasladar todas las entradas una unidad, los impares no aportan término extra y los pares sí. El resto es inferior a tres elevado al número de pasos y sólo se anula en una palabra de impares. -/
namespace CodexBAvocetasElRestoAlSumarUno
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBAvocetasCopias (puntas Visita amplia)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasUnSaltoQueVuelveAlIntervalo (impares)
open CodexBAvocetasUnaColumnaDePesoAlto (unos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def resto : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => 2*resto t (T x) + if x%2=0 then 3^peso t (T x) else 0

theorem paso (x : ℕ) :
    2*(T x+1)=3^(x%2)*(x+1)+(if x%2=0 then 1 else 0) := by
  rw [T]
  rcases Nat.mod_two_eq_zero_or_one x with e|e <;> simp [e] <;> omega

theorem identidad (t x : ℕ) :
    2^t*(iterar t x+1)=3^peso t x*(x+1)+resto t x := by
  induction t generalizing x with
  | zero => simp [iterar,peso,resto]
  | succ t ih =>
    rw [iterar,peso,pow_succ',mul_assoc,ih,resto,pow_add]
    have e := congrArg (fun v=>3^peso t (T x)*v) (paso x)
    split_ifs at e ⊢ <;> nlinarith only [e]

theorem limite (t x : ℕ) : resto t x<3^t := by
  induction t generalizing x with
  | zero => simp [resto]
  | succ t ih =>
    have v := Nat.pow_le_pow_right (by decide : 0<3) (pocos t (T x))
    have := ih (T x)
    rw [resto,pow_succ]
    split <;> omega

theorem nulo (h : resto t x=0) : 2^t∣x+1 := by
  have a := identidad t x
  rw [h,add_zero] at a
  exact (dos_potencias _ _).symm.dvd_of_dvd_mul_left ⟨_,a.symm⟩

end CodexBAvocetasElRestoAlSumarUno
#print axioms CodexBAvocetasElRestoAlSumarUno.paso
#print axioms CodexBAvocetasElRestoAlSumarUno.identidad
#print axioms CodexBAvocetasElRestoAlSumarUno.limite
#print axioms CodexBAvocetasElRestoAlSumarUno.nulo
