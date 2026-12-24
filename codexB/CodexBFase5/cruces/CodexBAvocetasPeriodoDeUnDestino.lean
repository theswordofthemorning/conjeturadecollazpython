import CodexBAvocetasDosSumandos

/- Codex B · R740 · Avocetas. Basta el resto del destino módulo nueve por tres a la potencia del peso. Una vuelta de los doses funciona a la vez para todos los pesos menores. -/
namespace CodexBAvocetasPeriodoDeUnDestino
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open Finset
open CodexBAvocetasCuentaDeUnaFibra
open CodexBAvocetasDosSumandos (nada dos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def periodo (w : ℕ) := 6*3^w

theorem cambia (j w y b : ℕ) : cuenta j w (y+9*3^w*b)=cuenta j w y := by
  induction j generalizing w y b with
  | zero =>
    have a : (y+9*3^w*b)%9=y%9 := by rw [mul_assoc];omega
    rw [inicial,inicial,a]
  | succ j ih =>
    have a : 2*(y+9*3^w*b)=2*y+9*3^w*(2*b) := by ring
    cases w with
    | zero => rw [nada,nada,a,ih]
    | succ w =>
      have h : (y+9*3^(w+1)*b)%3=y%3 := by rw [mul_assoc];omega
      rw [dos,dos,h,a,ih]
      split
      next e =>
        have t : (2*y+9*3^(w+1)*(2*b)-1)/3=(2*y-1)/3+9*3^w*(2*b) := by
          rw [show 9*3^(w+1)*(2*b)=3*(9*3^w*(2*b)) by ring]
          omega
        rw [t,ih]
      rfl

theorem potencia (W : ℕ) : ∃ t, 2^periodo W=1+9*3^W*t := by
  induction W with
  | zero => exact ⟨7,by decide⟩
  | succ W ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨t+9*3^W*t^2+27*(3^W)^2*t^3,?_⟩
    rw [show periodo (W+1)=periodo W*3 by unfold periodo;ring,pow_mul,h]
    ring

theorem giro {w W : ℕ} (l : w≤W) (j y : ℕ) :
    cuenta j w (2^periodo W*y)=cuenta j w y := by
  obtain ⟨t,e⟩ := potencia W
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [e,show (1+9*3^(w+k)*t)*y=y+9*3^w*(3^k*t*y) by ring,cambia]

end CodexBAvocetasPeriodoDeUnDestino
#print axioms CodexBAvocetasPeriodoDeUnDestino.cambia
#print axioms CodexBAvocetasPeriodoDeUnDestino.potencia
#print axioms CodexBAvocetasPeriodoDeUnDestino.giro
