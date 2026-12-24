import CodexBAvocetasElRegresoExigeGanancias

/- Codex B · R936 · Avocetas. Dos apariciones del mismo bloque fuerzan una congruencia binaria de los numeradores llevados al mismo denominador. Cada regla con ganancia fija un bit adicional. -/
namespace CodexBAvocetasUnBloqueFijaBitsDelIndice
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

open CodexBAvocetasElRegresoExigeGanancias (primitiva divide_B orden crece_B horizontal igual)

def Coinciden (E : ℕ → Fin 5) (i j m : ℕ) := ∀ r<m, E (i+r)=E (j+r)
def peso (E : ℕ → Fin 5) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => gana (E i)+peso E (i+1) m

theorem total (E : ℕ → Fin 5) (i m : ℕ) :
    veces E (i+m)=veces E i+peso E i m := by
  induction m generalizing i with
  | zero => simp [peso]
  | succ m ih =>
    rw [show i+(m+1)=i+1+m by omega,ih,veces,peso,add_assoc]

theorem coincide (u : Respeta f) (t : Cadena w f X E) (a : Coinciden E i j m)
    (h : B w X j=c*B w X i) : A w X j≡c*A w X i [MOD 2^peso E i m] := by
  induction m generalizing i j with
  | zero => simp [peso,Nat.ModEq];omega
  | succ m ih =>
    have r : E i=E j := a 0 (by omega)
    have p : Coinciden E (i+1) (j+1) m := by
      intro k l
      rw [show i+1+k=i+(k+1) by omega,show j+1+k=j+(k+1) by omega]
      exact a _ (by omega)
    obtain ⟨d,b⟩ := de_un_paso u t i
    obtain ⟨f₀,z⟩ := de_un_paso u t j
    rw [←r,h] at f₀ z
    have s : B w X (j+1)=c*B w X (i+1) := by rw [f₀,d];ring
    have y := (ih p s).mul_left' (2^gana (E i))
    rw [z,mul_left_comm (2^gana (E i)) c,b,mul_add,show
      c*(suma (E i)*B w X i)=suma (E i)*(c*B w X i) by ring] at y
    rw [peso,pow_add]
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) y

end CodexBAvocetasUnBloqueFijaBitsDelIndice
#print axioms CodexBAvocetasUnBloqueFijaBitsDelIndice.total
#print axioms CodexBAvocetasUnBloqueFijaBitsDelIndice.coincide
