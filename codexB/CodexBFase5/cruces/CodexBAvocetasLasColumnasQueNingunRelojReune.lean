import CodexBAvocetasLosAntecedentesDeUnConjunto

/- Codex B · R905 · Avocetas. La paridad impar impide todos los emparejamientos. La reducción de los índices 2^k x módulo 3^w pierde a lo sumo un factor tres en una ventana de tres pisos. -/
namespace CodexBAvocetasLasColumnasQueNingunRelojReune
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

open CodexBAvocetasUnaVueltaEnLosRestosUno (unos ajenos uno ajeno impar_D)
open CodexBAvocetasLaRespuestaMinoritaria (otros minoria abarca)
open CodexBAvocetasSeguirUnaExcepcionConcreta (Falla)
open CodexBAvocetasDecision (acierta)
open CodexBAvocetasElTableroTernarioConRelojes (ramas nivel lee_nivel paridad)
variable {q : ℕ}

open CodexBAvocetasLosAntecedentesDeUnConjunto (proyectados cota existe)

def impares (w : ℕ) (f : Fila) :=
  (range (3^w)).filter fun x=>x%3≠0 ∧ cuatro f (3^w) x=true

def faltan (w q : ℕ) :=
  (range (3^w)).filter fun x=>x%3≠0 ∧ acierta q (ramas (3^w) x)=false

theorem falla : x∈impares w f ↔ x<3^w ∧ x%3≠0 ∧ cuatro f (3^w) x=true := by
  simp [impares]

theorem testigo (p : 0<w) : x∈impares w f ↔ Falla f (w,x) := by
  rw [falla]
  change _ ↔ 0<w ∧ x%3≠0 ∧ x<3^w ∧ cuatro f (3^w) x=true
  tauto

theorem excluye (u : Respeta f) (w q : ℕ) : impares w f⊆faltan w q := by
  intro x a
  obtain ⟨c,p,t⟩ := falla.mp a
  refine mem_filter.mpr ⟨mem_range.mpr c,p,Bool.eq_false_iff.mpr ?_⟩
  exact fun h=>Bool.false_ne_true ((paridad u h).symm.trans t)

theorem copia (k : ℕ) (p : ∀ x∈S, x<3^w)
    (r : ∀ x∈S, 2^k*x%3^w∈A) : S.card≤A.card := by
  apply inyecta _ r
  intro x a y b e
  have h : 2^k*x ≡ 2^k*y [MOD 3^w] := e
  exact (Nat.ModEq.cancel_left_of_coprime (dos_potencias _ _).gcd_eq_one h).eq_of_lt_of_lt
    (p x a) (p y b)

theorem tres_pisos (k : ℕ) (p : ∀ x∈S, x<3*3^w)
    (r : ∀ x∈S, 2^k*x%3^w∈A) : S.card≤3*A.card := by
  apply tres_copias p _ r
  intro x _ y _ e
  have h : 2^k*x ≡ 2^k*y [MOD 3^w] := e
  exact Nat.ModEq.cancel_left_of_coprime (dos_potencias _ _).gcd_eq_one h

end CodexBAvocetasLasColumnasQueNingunRelojReune
#print axioms CodexBAvocetasLasColumnasQueNingunRelojReune.falla
#print axioms CodexBAvocetasLasColumnasQueNingunRelojReune.testigo
#print axioms CodexBAvocetasLasColumnasQueNingunRelojReune.excluye
#print axioms CodexBAvocetasLasColumnasQueNingunRelojReune.copia
#print axioms CodexBAvocetasLasColumnasQueNingunRelojReune.tres_pisos
