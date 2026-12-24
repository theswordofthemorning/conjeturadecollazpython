import CodexBAvocetasElPocoCrecimientoDeUnaVisita

/- Codex B · R1108 · Avocetas. Si la escala reflejada supera el umbral explícito, una reunión prolongada hasta d+t tiene los dos relojes después del corte, para t al menos tres. -/
namespace CodexBAvocetasNingunRelojAntesDelCorte
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasReflejo (menos retro vivo simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}
open CodexBAvocetasLasDosEscalasDelReflejo (escala pos tope sube techo cae suelo mitad)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (ramas lista prefijo corte valor extra adicion)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
variable {A B D E F G J K Q R U V X : ℕ}
open CodexBAvocetasElPrecioDeUnRelojAnterior (separa grande gasto)
open CodexBAvocetasElPocoCrecimientoDeUnaVisita (coste umbral tiempo lento grande_umbral)

def Alta (d k t : ℕ) := umbral t k*2^d<escala d k

theorem alta (g : Alta d k t) : umbral t k<2^d :=
  Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le g (techo ..))

theorem espacio (g : Alta d k t) : 2*k<2^d := by
  have v : 2*k≤2*3^t*k :=
    Nat.mul_le_mul_right k (Nat.le_mul_of_pos_right _ (by positivity))
  exact lt_of_le_of_lt (v.trans (grande_umbral ..)) (alta g)

theorem previo (g : Alta d k t) (h : 0<k) (z : 3≤t)
    (b : a≤d) (P : p≤3) (Q : q≤3) :
    iterar a (ramas d k q)≠iterar (d+t) (ramas d k p) := by
  intro f
  rw [sumar] at f
  have e := (adicion t (iterar d (ramas d k p))).1
  rw [←f] at e
  have j := espacio g
  have c := corte (by omega : k≤2^d) p
  have r := prefijo (by omega : k≤2^d) b q
  have m := grande (mitad j.le) c r e Q
  have u : p+1<2^t := by
    have := Nat.pow_le_pow_right (by decide : 0<2) z
    omega
  have v : Nat.Coprime (2^t) (3^peso t (iterar d (ramas d k p))*escala d k) := by
    unfold escala
    rw [←pow_add]
    exact (dos_potencias ..).symm
  have w := gasto (sube b k) c r e v u
  have l := cae d k
  rw [show 2^d=2^a*2^(d-a) by rw [←pow_add,Nat.add_sub_of_le b]] at l
  have j1 := tiempo (pos a k) (by positivity) l (cae a k) (suelo h a)
    (adicion ..).2 m w
  have j2 := lento m (by positivity) (techo ..) j1
  rw [←pow_add,Nat.add_sub_of_le b] at j2
  exact (show umbral t k*2^d<escala d k from g).not_ge j2

end CodexBAvocetasNingunRelojAntesDelCorte
#print axioms CodexBAvocetasNingunRelojAntesDelCorte.alta
#print axioms CodexBAvocetasNingunRelojAntesDelCorte.espacio
#print axioms CodexBAvocetasNingunRelojAntesDelCorte.previo
