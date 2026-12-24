import CodexBAvocetasElDenominadorDelCambio

/- Codex B · R935 · Avocetas. El denominador reducido sólo puede crecer por divisibilidad. Dos índices a escala con la misma fracción reducida exigen ganancia en cada paso intermedio. -/
namespace CodexBAvocetasElRegresoExigeGanancias
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (Collatz LlegaA1)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c x y z r n m i j k w D : ℕ} {f : Fila}

open CodexBAvocetasUnaFilaConDosEscalas (h Igual seis identidad primera intervalo inversa)

open CodexBAvocetasUnPeriodoEntreTresPisos (Periodo reduce al_par sube)

open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasElAmarreHastaVeinteVecesD (Todo)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDecision (encuentro)
variable {q : ℕ}

open CodexBAvocetasDosHijasOTresSinSaltarAltura (delta lee dos tres)
variable {e : Fin 5}
open CodexBAvocetasDosRamasRecuperanDocePisos (Cambio cambio propaga doce filas)

open CodexBAvocetasCincoReglasParaSeguirUnFallo (Legal mueve sigue)
variable {X : ℕ → ℕ} {E : ℕ → Fin 5}

open CodexBAvocetasUnaCadenaEnCadaAltura (Cadena camino existe excluye nunca)

open CodexBAvocetasContarLasGananciasDeTritos (gana veces limite crece divide sin_ganar)

open CodexBAvocetasElIndiceFijoOLosCerosQueCrecen (Anclada Creciente Profunda alternativa)

open CodexBAvocetasLaFraccionDeUnaExcepcion (suma comun denom num borde afin alza)

open CodexBAvocetasElDenominadorDelCambio (A B den nu tamano de_un_paso positivo)

theorem primitiva (w : ℕ) (X : ℕ → ℕ) (n : ℕ) : Nat.Coprime (B w X n) (A w X n) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by positivity))

theorem divide_B (u : Respeta f) (t : Cadena w f X E) (v : i≤j) :
    B w X i∣B w X j := by
  induction j,v using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    rw [(de_un_paso u t j).1]
    exact dvd_mul_of_dvd_right ih _

theorem orden (u : Respeta f) (t : Cadena w f X E) : Monotone (B w X) :=
  fun _ j a=>Nat.le_of_dvd (positivo u t j) (divide_B u t a)

theorem crece_B (u : Respeta f) (t : Cadena w f X E) (n : ℕ) :
    B w X (n+1)=B w X n ↔ gana (E n)=1 := by
  have b := positivo u t n
  rw [(de_un_paso u t n).1,gana]
  split <;> norm_num
  omega

theorem horizontal (u : Respeta f) (t : Cadena w f X E)
    (a : i≤n) (b : n<j) (e : gana (E n)=0) : B w X i<B w X j := by
  have g := orden u t a
  have l := orden u t (by omega : n+1≤j)
  have h := orden u t (by omega : n≤n+1)
  have c := (crece_B u t n).not.mpr (by omega)
  omega

theorem igual (u : Respeta f) (t : Cadena w f X E) (v : i≤j)
    (a : A w X i*B w X j=A w X j*B w X i) :
    B w X i=B w X j ∧ A w X i=A w X j ∧ ∀ n, i≤n → n<j → gana (E n)=1 := by
  have b : B w X j∣B w X i :=
    (primitiva w X j).dvd_of_dvd_mul_left (by rw [←a];exact dvd_mul_left ..)
  have l := Nat.dvd_antisymm (divide_B u t v) b
  rw [←l] at a
  refine ⟨l,Nat.eq_of_mul_eq_mul_right (positivo u t i) a,fun n r s=>?_⟩
  have d := orden u t r
  have c := orden u t (by omega : n+1≤j)
  have h := orden u t (by omega : n≤n+1)
  exact (crece_B u t n).mp (by omega)

end CodexBAvocetasElRegresoExigeGanancias
#print axioms CodexBAvocetasElRegresoExigeGanancias.primitiva
#print axioms CodexBAvocetasElRegresoExigeGanancias.divide_B
#print axioms CodexBAvocetasElRegresoExigeGanancias.orden
#print axioms CodexBAvocetasElRegresoExigeGanancias.crece_B
#print axioms CodexBAvocetasElRegresoExigeGanancias.horizontal
#print axioms CodexBAvocetasElRegresoExigeGanancias.igual
