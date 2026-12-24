import CodexBAvocetasLaFraccionDeUnaExcepcion

/- Codex B · R934 · Avocetas. Al reducir el índice sobre su escala, el denominador se conserva en las tres ganancias y se triplica en los otros dos pasos. El numerador satisface una ley afín de coeficientes pequeños. -/
namespace CodexBAvocetasElDenominadorDelCambio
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

def A (w : ℕ) (X : ℕ → ℕ) (n : ℕ) := num (3^(w+n)) (X n)
def B (w : ℕ) (X : ℕ → ℕ) (n : ℕ) := denom (3^(w+n)) (X n)

theorem den (D x : ℕ) : denom D x*comun D x=D := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
theorem nu (D x : ℕ) : num D x*comun D x=x := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)

theorem tamano (u : Respeta f) (t : Cadena w f X E) (n : ℕ) :
    0<A w X n ∧ A w X n<2*B w X n := by
  have a := (t.1 n).1
  have b := borde u (t.1 n)
  unfold A B
  constructor
  · rw [←nu (3^(w+n)) (X n)] at a
    exact Nat.pos_of_mul_pos_right a
  apply Nat.lt_of_mul_lt_mul_right (a:=comun (3^(w+n)) (X n))
  rw [nu,mul_assoc,den]
  exact b

theorem de_un_paso (u : Respeta f) (t : Cadena w f X E) (n : ℕ) :
    B w X (n+1)=3^(1-gana (E n))*B w X n ∧
    2^(gana (E n))*A w X (n+1)=A w X n+suma (E n)*B w X n := by
  have d := t.1 n
  obtain ⟨l,r⟩ := t.2 n
  have c := alza d.1 (borde u d) l
  have h := afin (impar_D (w+n)) l
  have p : 0<comun (3^(w+n)) (X n) := Nat.gcd_pos_of_pos_left _ (by positivity)
  unfold A B
  rw [←Nat.add_assoc,pow_succ',r]
  constructor
  · unfold denom
    rw [c]
    by_cases a : (E n).val<2
    · rw [gana,ite_eq_left a,pow_zero,one_mul,Nat.mul_div_assoc _ (show comun (3^(w+n)) (X n)∣3^(w+n)
        from Nat.gcd_dvd_left ..)]
      rfl
    rw [gana,ite_eq_right a,pow_one,Nat.mul_div_mul_left _ _ (by decide : 0<3)]
    simp
  apply Nat.eq_of_mul_eq_mul_right (show 0<comun (3*3^(w+n)) (mueve (3^(w+n)) (X n) (E n))
    by rw [c];positivity)
  rw [mul_assoc,nu,h,c]
  calc
    _ = (num (3^(w+n)) (X n)*comun (3^(w+n)) (X n)+suma (E n)*
        (denom (3^(w+n)) (X n)*comun (3^(w+n)) (X n)))*3^gana (E n) := by
      rw [nu,den,mul_comm]
    _ = _ := by ring

theorem positivo (u : Respeta f) (t : Cadena w f X E) (n : ℕ) : 0<B w X n := by
  have := tamano u t n
  omega

end CodexBAvocetasElDenominadorDelCambio
#print axioms CodexBAvocetasElDenominadorDelCambio.den
#print axioms CodexBAvocetasElDenominadorDelCambio.nu
#print axioms CodexBAvocetasElDenominadorDelCambio.tamano
#print axioms CodexBAvocetasElDenominadorDelCambio.de_un_paso
#print axioms CodexBAvocetasElDenominadorDelCambio.positivo
