import CodexBAvocetasTransportarLosTresBits

/- Codex B · R971 · Avocetas. El índice distinto gira por división entre dos módulo 3B. Para B potencia de tres su primer regreso se produce exactamente a los 2B pasos. -/
namespace CodexBAvocetasLaVueltaExactaDeLaDistinta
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
def vuelta (B z : ℕ) := fun n : ℕ=>(giro B)^[n] z

theorem paso (B z n : ℕ) : vuelta B z (n+1)=giro B (vuelta B z n) :=
  Function.iterate_succ_apply' ..

theorem suma (B z n m : ℕ) : vuelta B z (n+m)=vuelta B (vuelta B z n) m := by
  rw [add_comm]
  exact Function.iterate_add_apply ..

theorem dentro (o : B%2=1) (p : Punto B z) (n : ℕ) : Punto B (vuelta B z n) := by
  induction n with
  | zero => exact p
  | succ n ih => rw [paso];exact queda o ih

theorem inversa (o : B%2=1) (z n : ℕ) : 2^n*vuelta B z n≡z [MOD 3*B] := by
  induction n with
  | zero => rw [pow_zero,one_mul];exact Nat.ModEq.refl _
  | succ n ih =>
    rw [paso,pow_succ,mul_assoc]
    exact ((resto o _).mul_left _).trans ih

theorem caracteriza (p : Punto (3^k) z) (q : Punto (3^k) y) (n : ℕ) :
    vuelta (3^k) z n=y ↔ 2^n*y≡z [MOD 3^(k+1)] := by
  have t := inversa (impar_D k) z n
  rw [←pow_succ'] at t
  constructor
  · rintro rfl
    exact t
  intro h
  have a := (dentro (impar_D k) p n).1
  have b := q.1
  rw [←pow_succ'] at a b
  exact ((t.trans h.symm).cancel_left_of_coprime (dos_potencias _ _)).eq_of_lt_of_lt a b

theorem regreso (p : Punto (3^k) z) (n : ℕ) :
    vuelta (3^k) z n=z ↔ 2*3^k∣n := by
  rw [caracteriza p p]
  have g := ((Nat.prime_three.coprime_iff_not_dvd.mpr
    (show ¬3∣z from fun t=>p.2 (Nat.mod_eq_zero_of_dvd t))).pow_left (k+1)).gcd_eq_one
  constructor
  · intro a
    apply divide_orden
    apply Nat.ModEq.cancel_right_of_coprime g
    rwa [one_mul]
  rintro ⟨r,e⟩
  rw [e,pow_mul]
  simpa only [one_pow,one_mul,largo] using ((periodo k).pow r).mul_right z

end CodexBAvocetasLaVueltaExactaDeLaDistinta
#print axioms CodexBAvocetasLaVueltaExactaDeLaDistinta.paso
#print axioms CodexBAvocetasLaVueltaExactaDeLaDistinta.suma
#print axioms CodexBAvocetasLaVueltaExactaDeLaDistinta.dentro
#print axioms CodexBAvocetasLaVueltaExactaDeLaDistinta.inversa
#print axioms CodexBAvocetasLaVueltaExactaDeLaDistinta.caracteriza
#print axioms CodexBAvocetasLaVueltaExactaDeLaDistinta.regreso
