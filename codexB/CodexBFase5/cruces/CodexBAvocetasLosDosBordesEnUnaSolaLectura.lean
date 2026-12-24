import CodexBAvocetasLaSeparacionSeHeredaPorResta

/- Codex B · R1414 · Avocetas. En todo el intervalo ambas razones enteras se leen en los dos extremos, sin recorrer las alturas intermedias. -/
namespace CodexBAvocetasLosDosBordesEnUnaSolaLectura
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon)
open CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos (Superior)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida crece)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo valida_sup crece_sup)
open CodexBAvocetasUnMaximoSinEmpates (unidad)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasElIntervaloAntesDeLaMediante (lado_menor lado_mayor entre)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)
open CodexBAvocetasLaSeparacionSeHeredaPorResta (menor mayor)

def cociente (X Y : ℕ) := (X-1)/(X-Y)

theorem division (a : 0<Y) (b : Y<X) : cociente X Y≤q ↔ (q+1)*Y≤q*X := by
  have t : 0<X-Y := by omega
  rw [cociente,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul t,Nat.succ_eq_add_one,
      Nat.mul_sub,Nat.add_mul q 1 X,one_mul]
  omega

theorem positivo (a : 0<Y) (b : Y<X) : 1≤cociente X Y := by
  by_contra! u
  have h := (division a b).mp (show cociente X Y≤0 by omega)
  omega

theorem exacto (h : Par a r b s) (p : a≤d) (l : d<a+b) :
    tope d=cociente (2^a) (3^r) := by
  have c := division (by positivity) h.debajo (q:=tope d)
  apply le_antisymm
  · apply (CodexBAvocetasLaMenorRazonEnteraParaCadaPiso.minimo ..).mpr
    refine ⟨positivo (by positivity) h.debajo,fun m t v g=>?_⟩
    exact menor h (lt_of_le_of_lt t l) ((division (by positivity) h.debajo).mp le_rfl) g
  exact c.mpr ((valida d).2 _ p _ h.debajo)

theorem exacto_sup (h : Par a r b s) (p : b≤d) (l : d<a+b) :
    techo d=cociente (3^s) (2^b) := by
  apply le_antisymm
  · apply (CodexBAvocetasElFactorMinimoPorLaDerecha.minimo ..).mpr
    intro m t v g
    exact mayor h (lt_of_le_of_lt t l) ((division (by positivity) h.encima).mp le_rfl) g
  exact (division (by positivity) h.encima).mpr (valida_sup d _ p _ h.encima)

end CodexBAvocetasLosDosBordesEnUnaSolaLectura
#print axioms CodexBAvocetasLosDosBordesEnUnaSolaLectura.division
#print axioms CodexBAvocetasLosDosBordesEnUnaSolaLectura.positivo
#print axioms CodexBAvocetasLosDosBordesEnUnaSolaLectura.exacto
#print axioms CodexBAvocetasLosDosBordesEnUnaSolaLectura.exacto_sup
