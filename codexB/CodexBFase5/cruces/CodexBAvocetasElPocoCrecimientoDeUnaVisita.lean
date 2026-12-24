import CodexBAvocetasElPrecioDeUnRelojAnterior

/- Codex B · R1107 · Avocetas. El regreso desde la fecha final a una rama anterior al corte obliga a una de las alturas de poco crecimiento. El límite es polinómico en la distancia al borde. -/
namespace CodexBAvocetasElPocoCrecimientoDeUnaVisita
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

def coste (t k : ℕ) := (9*2^t+3^t)*k
def umbral (t k : ℕ) := 8*2^t*coste t k

theorem tiempo (b : 0<G) (s : 0<N) (x : D*N*J≤F*k) (y : D*K≤G*k) (a : D≤G*k)
    (r : R<3^t) (m : A*F≤8*2^t*G*N) (f : G≤A*J+(R+2^t*K)) :
    D≤coste t k := by
  have z : D*(A*J)≤8*2^t*G*k := by
    apply Nat.le_of_mul_le_mul_left _ s
    calc
      _ = A*(D*N*J) := by ring
      _ ≤ A*(F*k) := Nat.mul_le_mul_left _ x
      _ = A*F*k := by ring
      _ ≤ 8*2^t*G*N*k := Nat.mul_le_mul_right _ m
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ b
  calc
    _ ≤ D*(A*J+(R+2^t*K)) := Nat.mul_le_mul_left _ f
    _ = D*(A*J)+(D*R+2^t*(D*K)) := by ring
    _ ≤ 8*2^t*G*k+(G*k*3^t+2^t*(G*k)) :=
      Nat.add_le_add z (Nat.add_le_add (Nat.mul_le_mul a r.le) (Nat.mul_le_mul_left _ y))
    _ = _ := by unfold coste;ring

theorem lento (m : A*F≤8*2^t*G*N) (p : 0<A) (b : G≤D*D)
    (a : D≤coste t k) : F≤umbral t k*(D*N) := by
  calc
    _ ≤ A*F := Nat.le_mul_of_pos_left _ p
    _ ≤ 8*2^t*G*N := m
    _ ≤ 8*2^t*(coste t k*D)*N := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_right _ a)))
    _ = _ := by unfold umbral;ring

theorem grande_umbral (t k : ℕ) : 2*3^t*k≤umbral t k := by
  have h : 1≤2^t := by exact Nat.pow_pos (by decide)
  have g : 3^t*k≤coste t k := Nat.mul_le_mul_right k (Nat.le_add_left ..)
  rw [umbral,mul_assoc 2 (3^t)]
  exact (show 2*(3^t*k)≤_ from Nat.mul_le_mul (by omega : 2≤8*2^t) g)

end CodexBAvocetasElPocoCrecimientoDeUnaVisita
#print axioms CodexBAvocetasElPocoCrecimientoDeUnaVisita.tiempo
#print axioms CodexBAvocetasElPocoCrecimientoDeUnaVisita.lento
#print axioms CodexBAvocetasElPocoCrecimientoDeUnaVisita.grande_umbral
