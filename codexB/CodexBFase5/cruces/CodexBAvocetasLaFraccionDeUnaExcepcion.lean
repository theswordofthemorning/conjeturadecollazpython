import CodexBAvocetasElIndiceFijoOLosCerosQueCrecen

/- Codex B · R933 · Avocetas. Para un fallo se reduce la razón entre el índice y la potencia de tres. El extremo superior 2D nunca falla. La regla se escribe con una sola igualdad afín. -/
namespace CodexBAvocetasLaFraccionDeUnaExcepcion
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

def suma (e : Fin 5) : ℕ :=
  if e.val=1 ∨ e.val=4 then 1 else if e.val=3 then 2 else 0

def comun (D x : ℕ) := Nat.gcd D x
def denom (D x : ℕ) := D/comun D x
def num (D x : ℕ) := x/comun D x

theorem borde (u : Respeta f) (a : Cambio w x f) : x<2*3^w := by
  obtain ⟨_,c,r⟩ := a
  have p : 0<3^w := by positivity
  apply lt_of_le_of_ne c
  intro b
  subst x
  rw [show 2*3^w+3^w=3*3^w by omega] at r
  exact r (identidad u p)

theorem afin (o : D%2=1) (l : Legal x e) :
    2^(gana e)*mueve D x e=3^(gana e)*(x+suma e*D) := by
  fin_cases e <;> norm_num [Legal,gana,mueve,suma] at l ⊢ <;> omega

theorem retira (p : 0<y) (c : y<3*3^w) : comun (3*3^w) y=comun (3^w) y := by
  have a := Nat.gcd_dvd_left (3*3^w) y
  have b := Nat.gcd_dvd_right (3*3^w) y
  rw [←pow_succ'] at a b
  obtain ⟨k,l,t⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp a
  have h : k≤w := by
    by_contra s
    rw [show k=w+1 by omega] at t
    have z := Nat.le_of_dvd p b
    rw [t,pow_succ'] at z
    omega
  unfold comun
  rw [←pow_succ']
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (t.symm ▸ pow_dvd_pow 3 h) b
  exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left ..) (pow_dvd_pow _ (by omega)))
    (Nat.gcd_dvd_right ..)

theorem alza (p : 0<x) (c : x<2*3^w) (l : Legal x e) :
    comun (3*3^w) (mueve (3^w) x e)=3^(gana e)*comun (3^w) x := by
  by_cases h : e.val<2
  · have a : 0<mueve (3^w) x e ∧ mueve (3^w) x e<3*3^w := by
      unfold mueve
      split_ifs <;> omega
    rw [retira a.1 a.2,gana,ite_eq_left h,pow_zero,one_mul]
    have b := afin (impar_D w) l
    rw [gana,ite_eq_left h,pow_zero,pow_zero,one_mul,one_mul] at b
    rw [b,comun,Nat.gcd_add_mul_right_right]
    rfl
  have b := afin (impar_D w) l
  rw [gana,ite_eq_right h,pow_one,pow_one] at b
  have t : Nat.Coprime 2 (3*3^w) := by
    rw [←pow_succ']
    exact (show Nat.Coprime 2 3 by decide).pow_right _
  unfold comun
  rw [gana,ite_eq_right h,pow_one,←t.gcd_mul_left_cancel_right (mueve (3^w) x e),
    b,Nat.gcd_mul_left,Nat.gcd_add_mul_right_right]

end CodexBAvocetasLaFraccionDeUnaExcepcion
#print axioms CodexBAvocetasLaFraccionDeUnaExcepcion.borde
#print axioms CodexBAvocetasLaFraccionDeUnaExcepcion.afin
#print axioms CodexBAvocetasLaFraccionDeUnaExcepcion.retira
#print axioms CodexBAvocetasLaFraccionDeUnaExcepcion.alza
