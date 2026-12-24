import CodexBAvocetasCuantasCopiasAdmiteUnBloqueMixto

/- Codex B · R939 · Avocetas. Una cola periódica de reglas fija el mismo índice impar para siempre o gana en todos los pasos y multiplica el índice exactamente por 3^m en cada vuelta de longitud m. -/
namespace CodexBAvocetasLasDosColasPeriodicas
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

open CodexBAvocetasCuantasCopiasAdmiteUnBloqueMixto (Copias mismo_peso cierra)

def Periodica (E : ℕ → Fin 5) (i m : ℕ) := 0<m ∧ ∀ n≥i, E (n+m)=E n

theorem pares (a : Periodica E i m) (p : i≤n) (j : ℕ) : Coinciden E n (n+m) j := by
  intro r _
  rw [show n+m+r=n+r+m by omega,a.2 _ (by omega)]

theorem multiples (a : Periodica E i m) (p : i≤n) (k : ℕ) : E (n+k*m)=E n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,←add_assoc,a.2 _ (by omega),ih]

theorem sin_fin (a : Creciente E) (i K : ℕ) : ∃ n, K≤peso E i n := by
  obtain ⟨j,g⟩ := CodexBAvocetasElIndiceFijoOLosCerosQueCrecen.muchos a (veces E i+K)
  have t := crece E (by omega : j ≤ i+j)
  rw [total] at t
  exact ⟨j,by omega⟩

theorem ascenso (u : Respeta f) (t : Cadena w f X E) (a : Periodica E i m)
    (b : Creciente E) (p : i≤n) : Regreso w X E n (n+m) := by
  obtain ⟨j,l⟩ := sin_fin b n (2*B w X (n+m))
  have r := Nat.lt_pow_self (by decide : 1<2) (n:=peso E n j)
  exact misma u t (by omega) (pares a p j) (by omega)

theorem fija (t : Cadena w f X E) (a : Periodica E i m) (b : ¬Creciente E) :
    ∀ n≥i, X n=X i ∧ X i%2=1 ∧ (E n).val=0 := by
  obtain ⟨N,_,h⟩ := CodexBAvocetasElIndiceFijoOLosCerosQueCrecen.fija t b
  have l (n : ℕ) (p : i≤n) : (E n).val=0 := by
    have r := Nat.le_mul_of_pos_right N a.1
    rw [←multiples a p N]
    exact (h _ (by omega)).2
  have s (n : ℕ) (p : i≤n) : X n%2=1 := by
    have g := (t.2 n).1
    unfold Legal at g
    have := l n p
    split at g <;> omega
  intro n p
  refine ⟨?_,s i le_rfl,l n p⟩
  induction n,p using Nat.le_induction with
  | base => rfl
  | succ n p ih => rw [(t.2 n).2,mueve,ite_eq_left (l n p),ih]

theorem clasifica (u : Respeta f) (t : Cadena w f X E) (a : Periodica E i m) :
    (∀ n≥i, X n=X i ∧ X i%2=1 ∧ (E n).val=0) ∨
    (∀ n≥i, X (n+m)=3^m*X n ∧ gana (E n)=1 ∧ B w X (n+m)=B w X n ∧
      A w X (n+m)=A w X n) := by
  by_cases b : Creciente E
  · right
    intro n p
    have h := ascenso u t a b p
    have g := a.1
    exact ⟨escala h,h.2.2 _ le_rfl (by omega),h.1.symm,h.2.1.symm⟩
  exact .inl (fija t a b)

end CodexBAvocetasLasDosColasPeriodicas
#print axioms CodexBAvocetasLasDosColasPeriodicas.pares
#print axioms CodexBAvocetasLasDosColasPeriodicas.multiples
#print axioms CodexBAvocetasLasDosColasPeriodicas.sin_fin
#print axioms CodexBAvocetasLasDosColasPeriodicas.ascenso
#print axioms CodexBAvocetasLasDosColasPeriodicas.fija
#print axioms CodexBAvocetasLasDosColasPeriodicas.clasifica
