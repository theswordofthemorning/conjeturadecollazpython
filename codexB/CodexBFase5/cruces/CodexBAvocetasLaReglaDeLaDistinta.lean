import CodexBAvocetasUnaVueltaSinSalidas

/- Codex B · R974 · Avocetas. La posición distinta elige explícitamente la regla 2, 3 o 4, sin conocer los demás bits. La misma regla vale para cualquier factor de escala impar. -/
namespace CodexBAvocetasLaReglaDeLaDistinta
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBVentanaTernaria (largo periodo potencia)
open CodexBAvocetasElOrdenCompletoDelDos (divide_orden)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s : ℕ} {f g : Fila}
open CodexBAvocetasLaPosicionDistinta (Punto Distinta Sale tres una)
open CodexBAvocetasElCambioQueSeElige (par crea interior activa sale)
open CodexBAvocetasLosTresDigitosDeUnaVuelta (Flecha escala)
open CodexBAvocetasDividirDentroDeTresPisos (giro queda resto origen coincide flecha)
open CodexBAvocetasTransportarLosTresBits (avanza alternativa)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasLaVueltaExactaDeLaDistinta (vuelta paso suma dentro inversa caracteriza regreso)
open CodexBAvocetasLaVueltaCubreTodasLasParejas (todas cubre distintas)
open CodexBAvocetasUnaVueltaSinSalidas (Limpia Persiste Cambio conserva bloque rompe)
open CodexBAvocetasCincoReglasParaSeguirUnFallo (Legal mueve)
open CodexBAvocetasContarLasGananciasDeTritos (gana)
open CodexBAvocetasLaFraccionDeUnaExcepcion (afin)
open CodexBAvocetasUnaCadenaEnCadaAltura (Cadena)
open CodexBAvocetasLasDosColasPeriodicas (Periodica)
def regla (B z : ℕ) : Fin 5 :=
  if z%2=0 then (if 2*z≤3*B then 2 else 4) else (if 2*z≤3*B then 4 else 3)

theorem siempre (B z : ℕ) : gana (regla B z)=1 := by
  unfold regla
  split_ifs <;> rfl

theorem valida (o : B%2=1) (z : ℕ) : Legal (par B z) (regla B z) := by
  unfold regla par
  split_ifs <;> norm_num [Legal] <;> omega

theorem indice (o : B%2=1) (p : Punto B z) :
    2*par B (giro B z)=par B z+CodexBAvocetasLaFraccionDeUnaExcepcion.suma (regla B z)*B := by
  unfold Punto at p
  unfold regla par giro
  split_ifs <;> norm_num [CodexBAvocetasLaFraccionDeUnaExcepcion.suma] <;> omega

theorem alza (o : B%2=1) (p : Punto B z) (q : c%2=1) :
    Legal (c*par B z) (regla B z) ∧
    mueve (c*B) (c*par B z) (regla B z)=3*c*par B (giro B z) := by
  have a : Legal (c*par B z) (regla B z) := by
    rw [Legal,show (c*par B z)%2=(par B z)%2 by rw [Nat.mul_mod,q,one_mul,Nat.mod_mod]]
    exact valida o z
  refine ⟨a,?_⟩
  have l := afin (by rw [Nat.mul_mod,q,o] : (c*B)%2=1) a
  rw [siempre,pow_one,pow_one] at l
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  rw [l,show 2*(3*c*par B (giro B z))=3*c*(2*par B (giro B z)) by ring,indice o p]
  ring

end CodexBAvocetasLaReglaDeLaDistinta
#print axioms CodexBAvocetasLaReglaDeLaDistinta.siempre
#print axioms CodexBAvocetasLaReglaDeLaDistinta.valida
#print axioms CodexBAvocetasLaReglaDeLaDistinta.indice
#print axioms CodexBAvocetasLaReglaDeLaDistinta.alza
