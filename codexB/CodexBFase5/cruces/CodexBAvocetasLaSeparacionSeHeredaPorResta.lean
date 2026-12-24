import CodexBAvocetasRestarLosDosExtremos

/- Codex B · R1413 · Avocetas. La cota de cualquiera de los dos extremos vale hasta el siguiente cambio. -/
namespace CodexBAvocetasLaSeparacionSeHeredaPorResta
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon)
open CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos (Superior)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida crece)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo valida_sup crece_sup)
open CodexBAvocetasUnMaximoSinEmpates (unidad)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasElIntervaloAntesDeLaMediante (lado_menor lado_mayor entre)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)

theorem pasa (p : 0<W) (a : U≤V) (b : X≤W)
    (c : Y*W^B=U^(A+1)) (e : Z*X^B=V^(A+1)) (t : (q+1)*U≤q*V) :
    (q+1)*Y≤q*Z := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos p B)
  calc
    _ = ((q+1)*U)*U^A := by rw [mul_assoc,c,pow_succ',mul_assoc]
    _ ≤ (q*V)*V^A := Nat.mul_le_mul t (Nat.pow_le_pow_left a A)
    _ = (q*Z)*X^B := by rw [mul_assoc,←pow_succ',←e,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b B)

theorem menor (h : Par a r b s) (l : m<a+b) (t : (q+1)*3^r≤q*2^a)
    (g : 3^v<2^m) : (q+1)*3^v≤q*2^m := by
  obtain ⟨A,B,c,e⟩ := resta_izq h l g
  refine pasa (A:=A) (B:=B) (by positivity : 0<3^s) h.debajo.le h.encima.le ?_ ?_ t
  · rw [←pow_mul,←pow_add,e,pow_mul]
  rw [←pow_mul,←pow_add,c,pow_mul]

theorem mayor (h : Par a r b s) (l : m<a+b) (t : (q+1)*2^b≤q*3^s)
    (g : 2^m<3^v) : (q+1)*2^m≤q*3^v := by
  obtain ⟨A,B,c,e⟩ := resta_der h l g
  refine pasa (A:=A) (B:=B) (by positivity : 0<2^a) h.encima.le h.debajo.le ?_ ?_ t
  · rw [←pow_mul,←pow_add,c,pow_mul]
  rw [←pow_mul,←pow_add,e,pow_mul]

end CodexBAvocetasLaSeparacionSeHeredaPorResta
#print axioms CodexBAvocetasLaSeparacionSeHeredaPorResta.pasa
#print axioms CodexBAvocetasLaSeparacionSeHeredaPorResta.menor
#print axioms CodexBAvocetasLaSeparacionSeHeredaPorResta.mayor
