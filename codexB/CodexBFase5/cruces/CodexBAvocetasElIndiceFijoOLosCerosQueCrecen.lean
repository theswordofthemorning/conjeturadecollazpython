import CodexBAvocetasContarLasGananciasDeTritos

/- Codex B · R932 · Avocetas. Toda cadena acaba repitiendo el mismo índice impar y la regla cero, o termina conservando cualquier cantidad prefijada de ceros ternarios en todos los índices posteriores. -/
namespace CodexBAvocetasElIndiceFijoOLosCerosQueCrecen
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

def Anclada (X : ℕ → ℕ) (E : ℕ → Fin 5) :=
  ∃ N, X N%2=1 ∧ ∀ n≥N, X n=X N ∧ (E n).val=0

def Creciente (E : ℕ → Fin 5) := ∀ N, ∃ n≥N, 0<gana (E n)

def Profunda (X : ℕ → ℕ) := ∀ k : ℕ, ∃ N, ∀ n≥N, 3^k∣X n

theorem fija (h : Cadena w f X E) (a : ¬Creciente E) : Anclada X E := by
  unfold Creciente at a
  push Not at a
  obtain ⟨N,t⟩ := a
  have b (n : ℕ) (c : N≤n) : X (n+1)%2=1 ∧
      (X n%2=1 → X (n+1)=X n ∧ (E n).val=0) := by
    obtain ⟨l,r⟩ := h.2 n
    rw [r]
    exact sin_ganar (impar_D _) l (Nat.eq_zero_of_le_zero (t n c))
  refine ⟨N+1,(b N le_rfl).1,fun n p=>?_⟩
  have d : X n=X (N+1) := by
    induction n,p using Nat.le_induction with
    | base => rfl
    | succ n p ih => exact ((b n (by omega)).2 (by rw [ih];exact (b N le_rfl).1)).1.trans ih
  exact ⟨d,((b n (by omega)).2 (by rw [d];exact (b N le_rfl).1)).2⟩

theorem muchos (a : Creciente E) (k : ℕ) : ∃ N, k≤veces E N := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨N,v⟩ := ih
    obtain ⟨n,l,t⟩ := a N
    have b := crece E l
    exact ⟨n+1,by rw [veces];omega⟩

theorem profunda (h : Cadena w f X E) (a : Creciente E) : Profunda X := by
  intro k
  obtain ⟨N,p⟩ := muchos a k
  exact ⟨N,fun n c=>dvd_trans (pow_dvd_pow _ (p.trans (crece E c))) (divide h n)⟩

theorem alternativa (h : Cadena w f X E) : Anclada X E ∨ Profunda X := by
  by_cases a : Creciente E
  · exact .inr (profunda h a)
  exact .inl (fija h a)

theorem excluyentes (h : Cadena w f X E) (p : Anclada X E) (a : Profunda X) : False := by
  obtain ⟨N,_,t⟩ := p
  obtain ⟨k,l⟩ := a (X N)
  have b := l (max N k) (by omega)
  rw [(t _ (by omega : N≤max N k)).1] at b
  have z := Nat.le_of_dvd (h.1 N).1 b
  have c := Nat.lt_pow_self (by decide : 1<3) (n:=X N)
  omega

end CodexBAvocetasElIndiceFijoOLosCerosQueCrecen
#print axioms CodexBAvocetasElIndiceFijoOLosCerosQueCrecen.fija
#print axioms CodexBAvocetasElIndiceFijoOLosCerosQueCrecen.muchos
#print axioms CodexBAvocetasElIndiceFijoOLosCerosQueCrecen.profunda
#print axioms CodexBAvocetasElIndiceFijoOLosCerosQueCrecen.alternativa
#print axioms CodexBAvocetasElIndiceFijoOLosCerosQueCrecen.excluyentes
