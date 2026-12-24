import CodexBAvocetasLasDosVisitasAlCorte

/- Codex B · R1056 · Avocetas. El salto entre dos llegadas recorre literalmente las paridades del final de la columna. El peso de ese final acota tanto la visita como la separación entre los dos relojes. -/
namespace CodexBAvocetasElPesoDeUnaVisita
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

def tramo (d i n : ℕ) := peso d i-peso (d-n) i

theorem inicial (b : j≤d) (i q : ℕ) : peso j (rama d i q)=peso j i := by
  have h : 2^d*q=2^j*(2^(d-j)*q) := by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le b]
  unfold rama
  rw [h,(alzar ..).2]

theorem destino (g : Salto d i p q n) :
    iterar n (fin (peso d i) (iterar d i) p)=fin (peso d i) (iterar d i) q := by
  rw [←llega,←llega,g.2.2,←sumar,Nat.sub_add_cancel g.2.1]

theorem recorre (g : Salto d i p q n) (a : j≤n) :
    peso j (fin (peso d i) (iterar d i) p)=peso (d-n+j) i-peso (d-n) i := by
  have b := g.2.1
  rw [←llega,g.2.2,←inicial (by omega : d-n+j≤d) i q,
    ←inicial (by omega : d-n≤d) i q,suma]
  omega

theorem total (g : Salto d i p q n) :
    peso n (fin (peso d i) (iterar d i) p)=tramo d i n := by
  simpa only [tramo,Nat.sub_add_cancel g.2.1] using recorre g le_rfl

theorem orden (g : Caso d i p q r s n m) :
    tramo d i m≤tramo d i n ∧ tramo d i n≤tramo d i m+(n-m) := by
  have b := g.largo.2.1
  have c := g.orden
  have h := pocos (n-m) (iterar (d-n) i)
  have e := suma (d-n) (n-m) i
  rw [show d-n+(n-m)=d-m by omega] at e
  unfold tramo
  omega

theorem maximo (g : Salto d i p q n) (c : p≤3) (a : 0 < i) (b : i<2^d) :
    n<4*peso d i+2 := by
  have h := limite (show Firma d i (peso d i) (iterar d i) from ⟨b,rfl,rfl⟩)
  have l := positivo a d
  have u : fin (peso d i) (iterar d i) p<4*3^peso d i := by
    have := Nat.mul_le_mul_left (3^peso d i) c
    unfold fin
    omega
  have t : 2^n<2^(4*peso d i+2) := calc
    2^n ≤ 2^n*iterar n (fin (peso d i) (iterar d i) p) :=
      Nat.le_mul_of_pos_right _ (positivo (by unfold fin;omega) _)
    _ ≤ 4^peso n (fin (peso d i) (iterar d i) p)*fin (peso d i) (iterar d i) p := crece ..
    _ < 4^peso d i*(4*4^peso d i) := by
      rw [total g]
      exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
        (u.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))) (by positivity)
    _ = _ := by rw [pow_add,pow_mul];rw [show (2:ℕ)^4=4*4 by decide,mul_pow];ring
  exact Nat.lt_of_not_le fun v=>t.not_ge (Nat.pow_le_pow_right (by decide) v)

end CodexBAvocetasElPesoDeUnaVisita
#print axioms CodexBAvocetasElPesoDeUnaVisita.inicial
#print axioms CodexBAvocetasElPesoDeUnaVisita.destino
#print axioms CodexBAvocetasElPesoDeUnaVisita.recorre
#print axioms CodexBAvocetasElPesoDeUnaVisita.total
#print axioms CodexBAvocetasElPesoDeUnaVisita.orden
#print axioms CodexBAvocetasElPesoDeUnaVisita.maximo
