import CodexBAvocetasCuandoDosCopiasSonElMismoPunto

/- Codex B · R938 · Avocetas. Un bloque con p ganancias y al menos un paso sin ganancia no admite q+1 copias consecutivas si 2^(qp) alcanza el doble del denominador al empezar la segunda copia. -/
namespace CodexBAvocetasCuantasCopiasAdmiteUnBloqueMixto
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

open CodexBAvocetasUnBloqueFijaBitsDelIndice (Coinciden peso total coincide)

open CodexBAvocetasCuandoDosCopiasSonElMismoPunto (Regreso misma menos escala)

def Copias (E : ℕ → Fin 5) (i m q : ℕ) := Coinciden E i (i+m) (q*m)

theorem junto (E : ℕ → Fin 5) (i n m : ℕ) :
    peso E i (n+m)=peso E i n+peso E (i+n) m := by
  have a := total E i (n+m)
  rw [←add_assoc,total,total] at a
  omega

theorem mismo_peso (a : Coinciden E i j m) : peso E i m=peso E j m := by
  induction m generalizing i j with
  | zero => rfl
  | succ m ih =>
    have r : E i=E j := a 0 (by omega)
    have p : Coinciden E (i+1) (j+1) m := by
      intro k l
      rw [show i+1+k=i+(k+1) by omega,show j+1+k=j+(k+1) by omega]
      exact a _ (by omega)
    rw [peso,peso,r,ih p]

theorem repite (a : Copias E i m q) : peso E i (q*m)=q*peso E i m := by
  induction q with
  | zero => simp [peso]
  | succ q ih =>
    have p : Copias E i m q := by
      intro k l
      exact a k (by rw [Nat.succ_mul];omega)
    rw [Nat.succ_mul,add_comm (q*m),junto,←mismo_peso p,ih p,Nat.succ_mul,add_comm]

theorem cota (u : Respeta f) (t : Cadena w f X E) (a : Copias E i m q)
    (p : i≤n) (v : n < i+m) (r : gana (E n)=0) :
    2^(q*peso E i m)<2*B w X (i+m) := by
  rw [←repite a]
  exact menos u t a p v r

theorem cierra (u : Respeta f) (t : Cadena w f X E) (a : Copias E i m q)
    (l : 2*B w X (i+m)≤2^(q*peso E i m)) :
    X (i+m)=3^m*X i ∧ ∀ n, i≤n → n < i+m → gana (E n)=1 := by
  rw [←repite a] at l
  have g := misma u t (by omega) a l
  exact ⟨escala g,g.2.2⟩

end CodexBAvocetasCuantasCopiasAdmiteUnBloqueMixto
#print axioms CodexBAvocetasCuantasCopiasAdmiteUnBloqueMixto.junto
#print axioms CodexBAvocetasCuantasCopiasAdmiteUnBloqueMixto.mismo_peso
#print axioms CodexBAvocetasCuantasCopiasAdmiteUnBloqueMixto.repite
#print axioms CodexBAvocetasCuantasCopiasAdmiteUnBloqueMixto.cota
#print axioms CodexBAvocetasCuantasCopiasAdmiteUnBloqueMixto.cierra
