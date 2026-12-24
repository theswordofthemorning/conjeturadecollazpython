import CodexBAvocetasUnaCadenaEnCadaAltura

/- Codex B · R931 · Avocetas. Las tres reglas 2, 3 y 4 añaden un dígito ternario cero al índice. Las dos primeras conservan los dígitos ya ganados y dejan impar el nuevo índice. -/
namespace CodexBAvocetasContarLasGananciasDeTritos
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

def gana (e : Fin 5) : ℕ := if e.val<2 then 0 else 1

def veces (E : ℕ → Fin 5) : ℕ → ℕ
  | 0 => 0
  | n+1 => veces E n+gana (E n)

theorem limite (E : ℕ → Fin 5) (n : ℕ) : veces E n≤n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [veces,gana];split <;> omega

theorem crece (E : ℕ → Fin 5) : Monotone (veces E) :=
  monotone_nat_of_le_succ (fun n=>by rw [veces];omega)

theorem mitad (b : 3^k∣x) (r : x%2=0) : 3^k∣x/2 := by
  have l : 3^k∣2*(x/2) := by rwa [show 2*(x/2)=x by omega]
  exact ((show Nat.Coprime 3 2 by decide).pow_left k).dvd_of_dvd_mul_left l

theorem sube_una (o : D%2=1) (p : 3^k∣D) (a : 3^k∣x) (l : Legal x e) :
    3^(k+gana e)∣mueve D x e := by
  have b := Nat.dvd_add a p
  unfold Legal at l
  unfold mueve gana
  by_cases r : e.val<2
  · rw [ite_eq_left r,add_zero]
    split_ifs <;> first | exact a | exact b | omega
  rw [ite_eq_right r,pow_succ']
  have n : e.val≠0 := by omega
  have t : e.val≠1 := by omega
  rw [ite_eq_right n,ite_eq_right t]
  split
  · exact Nat.mul_dvd_mul_left _ (mitad a (by split at l <;> omega))
  split
  · rw [←mul_add]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_add (mitad a (by split at l <;> omega)) p)
  exact Nat.mul_dvd_mul_left _ (mitad b (by split at l <;> omega))

theorem divide (h : Cadena w f X E) (n : ℕ) : 3^(veces E n)∣X n := by
  induction n with
  | zero => simp [veces]
  | succ n ih =>
    obtain ⟨l,t⟩ := h.2 n
    rw [veces,t]
    have a := limite E n
    exact sube_una (impar_D _) (pow_dvd_pow 3 (by omega)) ih l

theorem sin_ganar (o : D%2=1) (l : Legal x e) (a : gana e=0) :
    mueve D x e%2=1 ∧ (x%2=1 → mueve D x e=x ∧ e.val=0) := by
  unfold Legal at l
  unfold gana at a
  unfold mueve
  split_ifs at l a ⊢ <;> omega

end CodexBAvocetasContarLasGananciasDeTritos
#print axioms CodexBAvocetasContarLasGananciasDeTritos.limite
#print axioms CodexBAvocetasContarLasGananciasDeTritos.crece
#print axioms CodexBAvocetasContarLasGananciasDeTritos.mitad
#print axioms CodexBAvocetasContarLasGananciasDeTritos.sube_una
#print axioms CodexBAvocetasContarLasGananciasDeTritos.divide
#print axioms CodexBAvocetasContarLasGananciasDeTritos.sin_ganar
