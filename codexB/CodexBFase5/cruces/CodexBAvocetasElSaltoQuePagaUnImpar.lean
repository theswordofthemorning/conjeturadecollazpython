import CodexBAvocetasUnPesoParaTodaLaZonaTemprana

/- Codex B · R1066 · Avocetas. En todo corte anterior las cuatro ramas siguen en progresión. Si una llegada visita a otra de índice positivo, necesita al menos un impar y paga como máximo tres pasos por cada impar. -/
namespace CodexBAvocetasElSaltoQuePagaUnImpar
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBEncuentroDieciseis (continua)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas izq der)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasContraccion (positivo)
open CodexBAvocetasRecortarElIndice (suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor)
open CodexBAvocetasCopias (puntas amplia)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b d e i j k l m n p q r s t u v w x y z M : ℕ}
open CodexBAvocetasLasDosVisitasAlCorte (rama fin Salto Reparto Caso llega ordena)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasUmbral (crece)
open CodexBAvocetasElPesoDeUnaVisita (tramo inicial destino recorre total orden maximo)
open CodexBAvocetasUnPesoParaTodaLaZonaTemprana (Temprana Acotados umbral adelanta finito)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnSoloPasoEntreLlegadas (coef)
open CodexBAvocetasElTerminoQueSobrevive (Sumas)
variable {W H K : ℕ}

def paso (d i t : ℕ) := 2^(d-t)*3^peso t i

theorem cuatro (l : t≤d) (i p : ℕ) :
    iterar t (rama d i p)=iterar t i+paso d i t*p := by
  unfold rama paso
  rw [show 2^d*p=2^t*(2^(d-t)*p) by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le l],
    (alzar ..).1]
  ring

theorem interior (l : t≤d) (h : 0 < i) (b : i<2^d) :
    0 < iterar t i ∧ iterar t i<paso d i t := by
  have a : i/2^t<2^(d-t) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add,Nat.sub_add_cancel l]
    exact b
  refine ⟨positivo h _,(suelo t i).trans_le ?_⟩
  unfold paso
  rw [mul_comm (2^_)]
  exact Nat.mul_le_mul_left _ a

theorem salto (a : 0<y) (b : y<M) (l : 0<n) (u : p≤3) (v : 0<q)
    (g : iterar n (y+M*p)=y+M*q) : n≤3*peso n (y+M*p) := by
  have x : y+M*p<4*M := by have := Nat.mul_le_mul_left M u;omega
  have z : M<y+M*q := by have := Nat.mul_le_mul_left M (show 1≤q from v);omega
  have c : 2^n<4^(peso n (y+M*p)+1) := by
    have f := crece n (y+M*p)
    rw [g] at f
    suffices t : 2^n*M<4^(peso n (y+M*p)+1)*M from Nat.lt_of_mul_lt_mul_right t
    calc
      _ ≤ 2^n*(y+M*q) := Nat.mul_le_mul_left _ z.le
      _ ≤ _ := f
      _ < _ := by rw [pow_succ,mul_assoc];exact Nat.mul_lt_mul_of_pos_left x (by positivity)
  have r : n<2*(peso n (y+M*p)+1) := by
    rw [show (4:ℕ)=2^2 by decide,←pow_mul] at c
    exact lt_of_not_ge fun e=>c.not_ge (Nat.pow_le_pow_right (by decide) e)
  by_cases e : peso n (y+M*p)=0
  · have k := divide_todo e
    rw [g,show n=1 by omega,pow_one,mul_add,mul_left_comm 2 M] at k
    have o := coef (by omega : 0<M) (a:=p) (b:=2*q) (by omega) (by omega)
    rw [o,Nat.mul_succ] at k
    omega
  omega

end CodexBAvocetasElSaltoQuePagaUnImpar
#print axioms CodexBAvocetasElSaltoQuePagaUnImpar.cuatro
#print axioms CodexBAvocetasElSaltoQuePagaUnImpar.interior
#print axioms CodexBAvocetasElSaltoQuePagaUnImpar.salto
