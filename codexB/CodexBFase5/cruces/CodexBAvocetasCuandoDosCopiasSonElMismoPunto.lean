import CodexBAvocetasUnBloqueFijaBitsDelIndice

/- Codex B · R937 · Avocetas. Si dos copias coinciden en un bloque con suficientes ganancias para cubrir el doble del segundo denominador, sus puntos reducidos son idénticos. Todas las reglas entre ambos ganan un trito. -/
namespace CodexBAvocetasCuandoDosCopiasSonElMismoPunto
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

def Regreso (w : ℕ) (X : ℕ → ℕ) (E : ℕ → Fin 5) (i j : ℕ) :=
  B w X i=B w X j ∧ A w X i=A w X j ∧ ∀ n, i≤n → n<j → gana (E n)=1

theorem misma (u : Respeta f) (t : Cadena w f X E) (v : i≤j) (a : Coinciden E i j m)
    (l : 2*B w X j≤2^peso E i m) : Regreso w X E i j := by
  obtain ⟨c,r⟩ := divide_B u t v
  have h : B w X j=c*B w X i := r.trans (mul_comm ..)
  have p := coincide u t a h
  have g : 0<c := by
    have b := positivo u t j
    rw [h] at b
    exact Nat.pos_of_mul_pos_right b
  have z : c*A w X i<2*B w X j := by
    rw [h,mul_left_comm 2 c]
    exact Nat.mul_lt_mul_of_pos_left (tamano u t i).2 g
  have q := p.eq_of_lt_of_lt ((tamano u t j).2.trans_le l) (z.trans_le l)
  exact igual u t v (by rw [q,h];ring)

theorem menos (u : Respeta f) (t : Cadena w f X E) (a : Coinciden E i j m)
    (p : i≤n) (q : n<j) (r : gana (E n)=0) :
    2^peso E i m < 2*B w X j := by
  by_contra! b
  have s := misma u t (by omega) a b
  exact (horizontal u t p q r).ne s.1

theorem escala (a : Regreso w X E i (i+j)) :
    X (i+j)=3^j*X i := by
  have b : X (i+j)*3^(w+i)=X i*3^(w+(i+j)) := by
    calc
      _ = A w X (i+j)*comun (3^(w+(i+j))) (X (i+j))*
          (B w X i*comun (3^(w+i)) (X i)) := by unfold A B;rw [nu,den]
      _ = A w X i*comun (3^(w+i)) (X i)*
          (B w X (i+j)*comun (3^(w+(i+j))) (X (i+j))) := by
            rw [a.1,a.2.1];ring
      _ = _ := by unfold A B;rw [nu,den]
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<3^(w+i))
  rw [b,←Nat.add_assoc,pow_add (3:ℕ) (w+i)]
  ring

end CodexBAvocetasCuandoDosCopiasSonElMismoPunto
#print axioms CodexBAvocetasCuandoDosCopiasSonElMismoPunto.misma
#print axioms CodexBAvocetasCuandoDosCopiasSonElMismoPunto.menos
#print axioms CodexBAvocetasCuandoDosCopiasSonElMismoPunto.escala
