import CodexBAvocetasElPeriodoMinimoDeLasReglas

/- Codex B · R977 · Avocetas. Se conserva el resto de dos a la escala por la posición distinta. En una salida el módulo se triplica y todos los dígitos anteriores quedan fijos. -/
namespace CodexBAvocetasElRestoQueSobrevive
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad seis)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasLaPosicionDistinta (Punto Distinta Sale una)
open CodexBAvocetasElCambioQueSeElige (par crea interior activa sale)
open CodexBAvocetasDividirDentroDeTresPisos (giro queda resto)
open CodexBAvocetasTransportarLosTresBits (avanza alternativa)
open CodexBAvocetasLaVueltaExactaDeLaDistinta (vuelta paso suma dentro inversa caracteriza regreso)
open CodexBAvocetasUnaVueltaSinSalidas (Limpia Persiste Cambio conserva bloque rompe)
open CodexBAvocetasUnaCadenaPeriodicaForzada (posiciones reglas repite periodica altura cadena)
open CodexBAvocetasElPeriodoMinimoDeLasReglas (minimo)
open CodexBAvocetasUnaCadenaEnCadaAltura (Cadena)
open CodexBAvocetasLasDosColasPeriodicas (Periodica)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s t : ℕ} {f g : Fila}
def En (f : Fila) (a l s k z : ℕ) :=
  l≤k ∧ Distinta f (3^s) (3^k) z ∧ 2^s*z≡a [MOD 3^l]

def Viva (f : Fila) (a l w : ℕ) := ∃ s k z, s+k=w ∧ En f a l s k z

theorem mantiene (p : En f a l s k z) (i : ℕ) :
    2^(s+i)*vuelta (3^k) z i≡a [MOD 3^l] := by
  have h := ((inversa (impar_D k) z i).of_mul_left 3).of_dvd (pow_dvd_pow 3 p.1)
  rw [pow_add,mul_assoc]
  exact (h.mul_left _).trans p.2.2

theorem sube (p : En f a l s k z) (r : Sale f (3^(s+i)) (3^k) (vuelta (3^k) z i)) :
    ∃ y, En f a l (s+i) (k+1) y ∧ y≡vuelta (3^k) z i [MOD 3^k] := by
  obtain ⟨y,d,h⟩ := sale r
  rw [←pow_succ'] at d
  exact ⟨y,⟨Nat.le.step p.1,d,((h.of_dvd (pow_dvd_pow 3 p.1)).mul_left _).trans
    (mantiene p i)⟩,h⟩

theorem siguiente (u : Respeta f) (p : En f a l s k z) :
    (∃ y, En f a l s (k+1) y ∧ y≡z [MOD 3^k]) ∨ En f a l (s+1) k (giro (3^k) z) := by
  by_cases t : Sale f (3^s) (3^k) z
  · exact Or.inl (sube (i:=0) p t)
  right
  have h := (avanza u (impar_D _) (by positivity) p.2.1 t).1
  rw [←pow_succ'] at h
  exact ⟨p.1,h,mantiene p 1⟩

theorem futuro (u : Respeta f) (p : Viva f a l w) (q : w≤n) : Viva f a l n := by
  induction n, q using Nat.le_induction with
  | base => exact p
  | succ n _ ih =>
    obtain ⟨s,k,z,rfl,t⟩ := ih
    rcases siguiente u t with ⟨y,b,_⟩|b
    · exact ⟨s,k+1,y,by omega,b⟩
    exact ⟨s+1,k,_,by omega,b⟩

end CodexBAvocetasElRestoQueSobrevive
#print axioms CodexBAvocetasElRestoQueSobrevive.mantiene
#print axioms CodexBAvocetasElRestoQueSobrevive.sube
#print axioms CodexBAvocetasElRestoQueSobrevive.siguiente
#print axioms CodexBAvocetasElRestoQueSobrevive.futuro
