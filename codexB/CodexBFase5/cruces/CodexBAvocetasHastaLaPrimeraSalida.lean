import CodexBAvocetasElRestoQueSobrevive

/- Codex B · R978 · Avocetas. Se sigue cada división hasta la primera salida posible, aunque la salida corresponda al otro lado del trío. Si la salida no existe hay una cadena de período mínimo conocido. -/
namespace CodexBAvocetasHastaLaPrimeraSalida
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
open CodexBAvocetasElRestoQueSobrevive (En Viva mantiene sube siguiente futuro)

def Salto (f : Fila) (s k z t y : ℕ) :=
  s≤t ∧ Limpia f (3^s) (3^k) z (t-s) ∧
  Sale f (3^t) (3^k) (vuelta (3^k) z (t-s)) ∧
  y≡vuelta (3^k) z (t-s) [MOD 3^k] ∧ Distinta f (3^t) (3^(k+1)) y

def Repite (f : Fila) (a l : ℕ) :=
  ∃ s k z, En f a l s k z ∧ Persiste f (3^s) (3^k) z

theorem primera (p : En f a l s k z) (q : ¬Persiste f (3^s) (3^k) z) :
    ∃ t y, Salto f s k z t y ∧ En f a l t (k+1) y := by
  classical
  unfold Persiste at q
  push Not at q
  let i := Nat.find q
  have d : Sale f (3^i*3^s) (3^k) (vuelta (3^k) z i) := Nat.find_spec q
  rw [mul_comm (3^i),←pow_add] at d
  obtain ⟨y,b,e⟩ := sube p d
  refine ⟨s+i,y,?_,b⟩
  rw [Salto,Nat.add_sub_cancel_left]
  exact ⟨by omega,fun _ h=>Nat.find_min q h,d,e,b.2.1⟩

theorem compatible (p : Salto f s k z t y) :
    2^t*y≡2^s*z [MOD 3^k] := by
  have e := (inversa (impar_D k) z (t-s)).of_mul_left 3
  have d := ((p.2.2.2.1.mul_left _).trans e).mul_left (2^s)
  rwa [←mul_assoc,←pow_add,Nat.add_sub_of_le p.1] at d

theorem periodo (u : Respeta f) (q : 0<l) (h : Repite f a l) :
    ∃ s k z, En f a l s k z ∧ Cadena (s+k) f (posiciones (3^s) (3^k) z) (reglas (3^k) z) ∧
    Periodica (reglas (3^k) z) 0 (2*3^k) ∧
    ∀ i m, Periodica (reglas (3^k) z) i m → 2*3^k∣m := by
  obtain ⟨s,k,z,v,t⟩ := h
  have d : 3∣3^k := dvd_pow_self _ (ne_of_gt (q.trans_le v.1))
  exact ⟨s,k,z,v,cadena u d v.2.1 t,periodica v.2.1.1,fun _ _=>minimo u d v.2.1 t⟩

end CodexBAvocetasHastaLaPrimeraSalida
#print axioms CodexBAvocetasHastaLaPrimeraSalida.primera
#print axioms CodexBAvocetasHastaLaPrimeraSalida.compatible
#print axioms CodexBAvocetasHastaLaPrimeraSalida.periodo
