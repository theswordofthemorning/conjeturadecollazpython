import CodexBAvocetasElPrecioDeCambiarUnBit

/- Codex B · R897 · Avocetas. Se usa el representante impar a de x módulo D y su imagen q. Los restos de 2^j q tienen a lo sumo tres antecedentes por valor de salida. -/
namespace CodexBAvocetasUnaVueltaEnLosRestosUno
open Finset
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par Fase Piso)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {w D x y z n e k j H : ℕ} {f g : Fila} {S A B C : Finset ℕ}

open CodexBAvocetasElPrecioDeCambiarUnBit (dif toma dos tres triangulo tres_copias inyecta dos_potencias)

def unos (D : ℕ) := (range D).filter fun x=>x%3=1
def ajenos (D : ℕ) (f : Fila) :=
  (range (3*D)).filter fun x=>x%3≠0 ∧ f x≠f (D+x)
def representante (D x : ℕ) := if x%2=1 then x else D+x
def mitad (D x : ℕ) := (3*representante D x+1)/2
def escala (D j x : ℕ) := 2^j*mitad D x%D
def vuelta (D e x : ℕ) := 4^e*(3*x+1)%D

theorem uno : x∈unos D ↔ x<D ∧ x%3=1 := by simp [unos]

theorem ajeno : x∈ajenos D f ↔ x<3*D ∧ x%3≠0 ∧ f x≠f (D+x) := by
  simp [ajenos]

theorem impar_D (w : ℕ) : 3^w%2=1 :=
  Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=w))

theorem datos (o : D%2=1) (p : x∈unos D) :
    representante D x%2=1 ∧ 2*mitad D x=3*representante D x+1 ∧
    mitad D x<3*D ∧ mitad D x%3≠0 := by
  obtain ⟨c,a⟩ := uno.mp p
  unfold mitad representante
  split <;> omega

theorem proyecta (o : D%2=1) (p : x∈unos D) :
    2*mitad D x ≡ 3*x+1 [MOD D] := by
  rw [(datos o p).2.1]
  apply Nat.ModEq.add_right
  apply Nat.ModEq.mul_left
  unfold representante
  split
  · exact Nat.ModEq.refl _
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl D)).add_right x

theorem final (o : D%2=1) (p : x∈unos D) (e : ℕ) :
    escala D (2*e+1) x=vuelta D e x := by
  unfold escala vuelta
  rw [pow_succ,pow_mul,show 2^2=4 by decide,mul_assoc]
  exact (proyecta o p).mul_left _

theorem colision (p : x∈unos (3^(w+1))) (r : y∈unos (3^(w+1)))
    (a : escala (3^(w+1)) j x=escala (3^(w+1)) j y) : x≡y [MOD 3^w] := by
  have e : 2^j*mitad (3^(w+1)) x ≡ 2^j*mitad (3^(w+1)) y [MOD 3^(w+1)] := a
  have b := Nat.ModEq.cancel_left_of_coprime (dos_potencias _ _).gcd_eq_one e
  have o := impar_D (w+1)
  have h := (proyecta o p).symm.trans ((b.mul_left 2).trans (proyecta o r))
  have c := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) h
  rw [pow_succ'] at c
  exact Nat.ModEq.mul_left_cancel' (by decide : 3≠0) c

end CodexBAvocetasUnaVueltaEnLosRestosUno
#print axioms CodexBAvocetasUnaVueltaEnLosRestosUno.uno
#print axioms CodexBAvocetasUnaVueltaEnLosRestosUno.ajeno
#print axioms CodexBAvocetasUnaVueltaEnLosRestosUno.impar_D
#print axioms CodexBAvocetasUnaVueltaEnLosRestosUno.datos
#print axioms CodexBAvocetasUnaVueltaEnLosRestosUno.proyecta
#print axioms CodexBAvocetasUnaVueltaEnLosRestosUno.final
#print axioms CodexBAvocetasUnaVueltaEnLosRestosUno.colision
