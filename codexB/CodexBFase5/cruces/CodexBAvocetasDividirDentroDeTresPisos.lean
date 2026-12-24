import CodexBAvocetasElCambioQueSeElige

/- Codex B · R969 · Avocetas. La división por dos módulo 3B permuta las posiciones. La pareja elegida tiene siempre una de las tres flechas de ganancia hacia la nueva pareja. -/
namespace CodexBAvocetasDividirDentroDeTresPisos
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
def giro (B z : ℕ) := if z%2=0 then z/2 else (z+3*B)/2

theorem queda (o : B%2=1) (p : Punto B z) : Punto B (giro B z) := by
  unfold Punto at *
  unfold giro
  split <;> omega

theorem resto (o : B%2=1) (z : ℕ) : 2*giro B z≡z [MOD 3*B] := by
  unfold giro
  split
  · rw [show 2*(z/2)=z by omega]
  rw [show 2*((z+3*B)/2)=z+3*B by omega]
  exact Nat.add_mod_right _ _

theorem origen (o : B%2=1) (p : Punto B y) : ∃ x, Punto B x ∧ giro B x=y := by
  unfold Punto at p
  by_cases a : 2*y<3*B
  · exact ⟨2*y,⟨a,by omega⟩,by unfold giro;split <;> omega⟩
  exact ⟨2*y-3*B,⟨by omega,by omega⟩,by unfold giro;split <;> omega⟩

theorem coincide (o : B%2=1) (a : giro B x≡giro B z [MOD B]) : x≡z [MOD B] :=
  ((resto o x).of_mul_left 3).symm.trans ((a.mul_left 2).trans ((resto o z).of_mul_left 3))

theorem flecha (o : B%2=1) (p : Punto B z) :
    Flecha B (par B z) (par B (giro B z)) := by
  unfold Punto at p
  by_cases a : z%2=0
  · by_cases l : 2*z≤3*B
    · exact ⟨0,by omega,by unfold par giro;split_ifs <;> omega⟩
    exact ⟨1,by omega,by unfold par giro;split_ifs <;> omega⟩
  by_cases l : 2*z≤3*B
  · exact ⟨1,by omega,by unfold par giro;split_ifs <;> omega⟩
  exact ⟨2,by omega,by unfold par giro;split_ifs <;> omega⟩

end CodexBAvocetasDividirDentroDeTresPisos
#print axioms CodexBAvocetasDividirDentroDeTresPisos.queda
#print axioms CodexBAvocetasDividirDentroDeTresPisos.resto
#print axioms CodexBAvocetasDividirDentroDeTresPisos.origen
#print axioms CodexBAvocetasDividirDentroDeTresPisos.coincide
#print axioms CodexBAvocetasDividirDentroDeTresPisos.flecha
