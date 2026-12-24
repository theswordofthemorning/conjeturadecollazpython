import CodexBAvocetasUnaCadenaPeriodicaForzada

/- Codex B · R976 · Avocetas. El período exacto 2B de la posición distinta se conserva en las reglas de la cadena sin salidas, incluso si se descarta un prefijo cualquiera. -/
namespace CodexBAvocetasElPeriodoMinimoDeLasReglas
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
open CodexBAvocetasLaReglaDeLaDistinta (regla siempre alza)
open CodexBAvocetasUnaCadenaPeriodicaForzada (posiciones reglas repite periodica altura cadena)
theorem identifica (d : 3∣3^k) (r : par (3^k) z=1) :
    z=1 := by
  have q : 0<3^k := by positivity
  unfold par at r
  split at r <;> omega

theorem regresa (p : Punto (3^k) z) (i : ℕ) :
    ∃ n≥i, vuelta (3^k) z n=1 := by
  have v : 0<3^k := by positivity
  obtain ⟨j,_,l⟩ := todas (dentro (impar_D _) p i) (y:=1) ⟨by omega,by decide⟩
  exact ⟨i+j,by omega,by rw [suma,l]⟩

theorem minimo (u : Respeta f) (d : 3∣3^k) (p : Distinta f (3^s) (3^k) z)
    (t : Persiste f (3^s) (3^k) z) (r : Periodica (reglas (3^k) z) i m) :
    2*3^k∣m := by
  have q := CodexBAvocetasLasDosColasPeriodicas.clasifica u (cadena u d p t) r
  rcases q with b|b
  · have h := (b i le_rfl).2.2
    have l := siempre (3^k) (vuelta (3^k) z i)
    unfold reglas at h
    rw [gana,h] at l
    contradiction
  obtain ⟨n,v,e⟩ := regresa p.1 i
  have a := (b n v).1
  unfold posiciones at a
  rw [show 3^(n+m)*3^s=3^m*(3^n*3^s) by rw [add_comm n m,pow_add,mul_assoc],
    mul_assoc (3^m),e] at a
  have l := Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.eq_of_mul_eq_mul_left (by positivity) a)
  have h : par (3^k) 1=1 := by
    have : 0<3^k := by positivity
    rw [par,ite_eq_left (by omega)]
  rw [h] at l
  have b := identifica d l
  apply (regreso (dentro (impar_D _) p.1 n) m).mp
  rw [←suma,b,e]

end CodexBAvocetasElPeriodoMinimoDeLasReglas
#print axioms CodexBAvocetasElPeriodoMinimoDeLasReglas.identifica
#print axioms CodexBAvocetasElPeriodoMinimoDeLasReglas.regresa
#print axioms CodexBAvocetasElPeriodoMinimoDeLasReglas.minimo
