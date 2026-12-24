import CodexBAvocetasLasDosColasPeriodicas

/- Codex B · R940 · Avocetas. Para la potencia 3^(k+1), cualquier retorno de dos elevado a m hasta el residuo uno exige que 2·3^k divida m. Se prueba por la cantidad de unidades que recorre el dos. -/
namespace CodexBAvocetasElOrdenCompletoDelDos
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

theorem corta (h : 2^m≡1 [MOD D]) (i : ℕ) : 2^(i%m)≡2^i [MOD D] := by
  have a := (h.pow (i/m)).mul_left (2^(i%m))
  rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at a
  exact a.symm

theorem al_menos (p : 0<m) (h : 2^m≡1 [MOD 3^(k+1)]) : largo k≤m := by
  have v : unidades k ⊆ (range m).image fun i=>2^i%3^(k+1) := by
    intro x t
    obtain ⟨b,l⟩ := margen t
    obtain ⟨i,_,r⟩ := potencia b k
    have a : 2^(i%m)%3^(k+1)=x%3^(k+1) := (corta h i).trans r
    rw [Nat.mod_eq_of_lt l] at a
    exact mem_image.mpr ⟨i%m,mem_range.mpr (Nat.mod_lt _ p),a⟩
  have q := (card_le_card v).trans card_image_le
  rwa [cantidad,card_range] at q

theorem divide_orden (h : 2^m≡1 [MOD 3^(k+1)]) : largo k∣m := by
  have p : 0<largo k := by unfold largo;positivity
  apply Nat.dvd_of_mod_eq_zero
  by_contra e
  have b := al_menos (Nat.pos_of_ne_zero e) ((recorta m k).trans h)
  exact (Nat.mod_lt m p).not_ge b

theorem forma (w : ℕ) (X : ℕ → ℕ) (i : ℕ) : ∃ k≤w+i, B w X i=3^k := by
  apply (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
  exact ⟨comun (3^(w+i)) (X i),(den ..).symm⟩

end CodexBAvocetasElOrdenCompletoDelDos
#print axioms CodexBAvocetasElOrdenCompletoDelDos.corta
#print axioms CodexBAvocetasElOrdenCompletoDelDos.al_menos
#print axioms CodexBAvocetasElOrdenCompletoDelDos.divide_orden
#print axioms CodexBAvocetasElOrdenCompletoDelDos.forma
