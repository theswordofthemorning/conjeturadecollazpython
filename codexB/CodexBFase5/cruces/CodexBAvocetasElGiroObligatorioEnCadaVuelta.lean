import CodexBAvocetasElOrdenCompletoDelDos

/- Codex B · R941 · Avocetas. Después de p ganancias el numerador multiplicado por 2^p devuelve el resto inicial en el denominador de partida. En el caso periódico que gana tritos se obtiene un divisor explícito de la longitud. -/
namespace CodexBAvocetasElGiroObligatorioEnCadaVuelta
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

open CodexBAvocetasLasDosColasPeriodicas (Periodica ascenso clasifica)
open Finset
open CodexBVentanaTernaria (largo potencia recorta)
open CodexBUnaPosicion (unidades cantidad margen)

open CodexBAvocetasElOrdenCompletoDelDos (divide_orden forma)

theorem giro (u : Respeta f) (t : Cadena w f X E) (i m : ℕ) :
    2^peso E i m*A w X (i+m) ≡ A w X i [MOD B w X i] := by
  induction m generalizing i with
  | zero => simp [peso,Nat.ModEq]
  | succ m ih =>
    have l := divide_B u t (by omega : i ≤ i+1)
    have p := ((ih (i+1)).of_dvd l).mul_left (2^gana (E i))
    have d : suma (E i)*B w X i≡0 [MOD B w X i] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left ..)
    rw [peso,pow_add,mul_assoc,show i+(m+1)=i+1+m by omega]
    apply p.trans
    rw [(de_un_paso u t i).2]
    simpa only [add_zero] using d.add_left (A w X i)

theorem completo (a : ∀ n, i≤n → n < i+m → gana (E n)=1) : peso E i m=m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    have b : ∀ n, i+1≤n → n < i+1+m → gana (E n)=1 :=
      fun n p l=>a n (by omega) (by omega)
    rw [peso,a _ le_rfl (by omega),ih b,add_comm]

theorem vuelve (u : Respeta f) (t : Cadena w f X E) (a : Regreso w X E i (i+m)) :
    2^m≡1 [MOD B w X i] := by
  have r := giro u t i m
  rw [completo a.2.2,←a.2.1] at r
  apply Nat.ModEq.cancel_left_of_coprime (primitiva w X i).gcd_eq_one
  rwa [mul_comm (A w X i) (2^m),mul_one]

theorem periodo (u : Respeta f) (t : Cadena w f X E) (a : Regreso w X E i (i+m))
    (h : B w X i=3^(k+1)) : 2*3^k∣m := by
  have r := vuelve u t a
  rw [h] at r
  exact divide_orden r

theorem minimo (u : Respeta f) (t : Cadena w f X E) (a : Periodica E i m)
    (b : Creciente E) :
    B w X i=1 ∨ ∃ k, B w X i=3^(k+1) ∧ 2*3^k∣m := by
  obtain ⟨k,_,h⟩ := forma w X i
  cases k with
  | zero => exact .inl h
  | succ k => exact .inr ⟨k,h,periodo u t (ascenso u t a b le_rfl) h⟩

end CodexBAvocetasElGiroObligatorioEnCadaVuelta
#print axioms CodexBAvocetasElGiroObligatorioEnCadaVuelta.giro
#print axioms CodexBAvocetasElGiroObligatorioEnCadaVuelta.completo
#print axioms CodexBAvocetasElGiroObligatorioEnCadaVuelta.vuelve
#print axioms CodexBAvocetasElGiroObligatorioEnCadaVuelta.periodo
#print axioms CodexBAvocetasElGiroObligatorioEnCadaVuelta.minimo
