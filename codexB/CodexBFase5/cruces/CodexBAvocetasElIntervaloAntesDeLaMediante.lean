import CodexBAvocetasDosFraccionesConsecutivas

/- Codex B · R1411 · Avocetas. Antes de sumar denominadores, las parejas de exponentes se sitúan por fuera del intervalo. -/
namespace CodexBAvocetasElIntervaloAntesDeLaMediante
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon)
open CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos (Superior)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida crece)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo valida_sup crece_sup)
open CodexBAvocetasUnMaximoSinEmpates (unidad)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)

theorem lado_menor (h : Par a r b s) (g : 3^v<2^m) : b*v<s*m := by
  by_contra! e
  have t := Nat.pow_lt_pow_left g h.derecha.ne'
  have p := Nat.pow_le_pow_left h.encima.le m
  rw [←pow_mul,mul_comm v,←pow_mul,mul_comm m] at t
  rw [←pow_mul,←pow_mul] at p
  exact t.not_ge (p.trans (Nat.pow_le_pow_right (by decide) e))

theorem lado_mayor (h : Par a r b s) (g : 2^m<3^v) : r*m<a*v := by
  by_contra! e
  have t := Nat.pow_lt_pow_left g h.izquierda.ne'
  have p := Nat.pow_le_pow_left h.debajo.le m
  rw [←pow_mul,mul_comm m,←pow_mul,mul_comm v] at t
  rw [←pow_mul,←pow_mul] at p
  exact t.not_ge ((Nat.pow_le_pow_right (by decide) e).trans p)

theorem entre (h : Par a r b s) (l : b*v<s*m) (u : r*m<a*v) :
    a+b≤m := by
  have e := h.unidad
  have t := Nat.mul_le_mul_left a (show b*v+1≤s*m from l)
  have p := Nat.mul_le_mul_left b (show r*m+1≤a*v from u)
  rw [mul_add,mul_one,←mul_assoc a s,e,add_mul,one_mul] at t
  rw [mul_add,mul_one,←mul_assoc b r,mul_left_comm b a] at p
  omega

end CodexBAvocetasElIntervaloAntesDeLaMediante
#print axioms CodexBAvocetasElIntervaloAntesDeLaMediante.lado_menor
#print axioms CodexBAvocetasElIntervaloAntesDeLaMediante.lado_mayor
#print axioms CodexBAvocetasElIntervaloAntesDeLaMediante.entre
