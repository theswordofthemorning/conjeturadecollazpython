import CodexBDistingueDosRamas

/- Codex B · R288. Un mismo ancho k identifica todas las V de
   las posiciones 0..k de TODOS los sitios menores que 2^w,
   con k≥37w. No se da el tipo terminal de ninguna palabra. -/
namespace CodexBTreintaYSietePorBit
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBCuatroCifrasYElExtremo (Igual)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBCuantasCifrasPuedenSubir (cota)
open CodexBAlturaSegunLasCifras (libre)
open CodexBDistingueDosRamas (exacta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y w k i j z r : ℕ}
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 510

def techo (k : ℕ) := (485*k+305)/306
def corte (w k : ℕ) := w+techo k-k-3

theorem potencia (k : ℕ) : 3^k ≤ 2^techo k := by
  apply (Nat.pow_le_pow_iff_left (by decide : 306≠0)).mp
  rw [←pow_mul 3,←pow_mul 2,mul_comm k,pow_mul 3]
  exact (Nat.pow_le_pow_left (by decide +kernel : 3^306≤2^485) k).trans (by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold techo;omega))

theorem cuentas (a : 0<w) (b : 37*w≤k) :
    k+corte w k+3=w+techo k ∧ corte w k≤k ∧
    5+techo (corte w k) ≤ 5*(k-corte w k)/2 := by
  unfold corte techo
  omega

theorem altura (p : Sitio x) (l : x<2^w) (a : 0<w) (b : 37*w≤k) (u : i≤k) :
    U^[i] x<8*2^corte w k := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^k)
  calc
    _ ≤ 3^k*(x+1) := libre p ((cota x i).trans u)
    _ ≤ 2^techo k*2^w := Nat.mul_le_mul (potencia k) l
    _ = _ := by
      rw [←pow_add,add_comm (techo k),←(cuentas a b).1,pow_add,pow_add]
      ring

theorem presupuesto (a : 0<w) (b : 37*w≤k) :
    32*3^corte w k ≤ 2^(5*(k-corte w k)/2) := by
  calc
    _ ≤ 2^5*2^techo (corte w k) := Nat.mul_le_mul_left _ (potencia _)
    _ ≤ _ := by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (cuentas a b).2.2

theorem triangula (p : Sitio x) (q : Sitio y) (l : x<2^w) (r : y<2^w)
    (b : 37*w≤k) (u : i≤k) (v : j≤k) :
    Igual (U^[i] x) (U^[j] y) k ↔ U^[i] x=U^[j] y := by
  have a : 0<w := by
    by_contra! g
    rw [show w=0 by omega,pow_zero] at l
    unfold Sitio at p
    omega
  have t := altura q r a b v
  exact exacta (mantiene p i) (mantiene q j) (altura p l a b u) (by omega)
    (presupuesto a b) (by have := (cuentas a b).2.1;omega)

end CodexBTreintaYSietePorBit
#print axioms CodexBTreintaYSietePorBit.potencia
#print axioms CodexBTreintaYSietePorBit.cuentas
#print axioms CodexBTreintaYSietePorBit.altura
#print axioms CodexBTreintaYSietePorBit.presupuesto
#print axioms CodexBTreintaYSietePorBit.triangula

