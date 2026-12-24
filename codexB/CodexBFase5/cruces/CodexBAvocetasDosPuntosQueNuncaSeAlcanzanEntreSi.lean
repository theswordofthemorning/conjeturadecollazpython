import CodexBAvocetasLosDosQuintosDecidenElSegundoDesvio

/- Codex B · R1801 · Avocetas. Las órbitas de los extremos 1 y 4/5 son disjuntas y no vuelven al inicio. -/
namespace CodexBAvocetasDosPuntosQueNuncaSeAlcanzanEntreSi
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa distinta)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango)
open CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes (pausa doble paso siempre estrecha)
open CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito (Grupo extremos derecha encadena entorno)
open CodexBAvocetasMoverTodosLosCortesAUnaFechaAnterior (Valida)
open Finset
variable {h i j k l m n p q r s t B H L : ℕ}
variable {α β θ η ω : ℚ}
variable {F : Finset ℚ}

def Limpia (θ : ℚ) :=
  ∀n m : ℕ, (2:ℚ)^(n+1)≠θ*3^m ∧ (4/5:ℚ)*2^(n+1)≠θ*3^m

theorem impar (n m : ℕ) : (2:ℚ)^(n+1)≠3^m :=
  fun h=>distinta n m (by exact_mod_cast h)

theorem no_cinco (n m : ℕ) : 4*(2:ℚ)^n≠5*3^m := by
  intro e
  have t : 4*(2:ℕ)^n=5*3^m := by exact_mod_cast e
  have f : 5 ∣ 4*(2:ℕ)^n := ⟨_,t⟩
  have g := (Nat.prime_five.dvd_mul.mp f).resolve_left (by decide)
  exact (by decide : ¬5 ∣ (2:ℕ)) (Nat.prime_five.dvd_of_dvd_pow g)

theorem uno : Limpia 1 := by
  intro n m
  rw [one_mul]
  refine ⟨impar n m,fun t=>no_cinco (n+1) m ?_⟩
  linarith

theorem quintos : Limpia (4/5) := by
  intro n m
  constructor
  · intro h
    have t : 4*(3:ℕ)^m=5*2^(n+1) := by
      exact_mod_cast (show 4*(3:ℚ)^m=5*2^(n+1) by linarith)
    have f : 5 ∣ 4*(3:ℕ)^m := ⟨_,t⟩
    have g := (Nat.prime_five.dvd_mul.mp f).resolve_left (by decide)
    exact (by decide : ¬5 ∣ (3:ℕ)) (Nat.prime_five.dvd_of_dvd_pow g)
  · exact fun e=>impar n m (mul_left_cancel₀ (by norm_num : (4/5:ℚ)≠0) e)

def rev (θ : ℚ) := if θ≤2/3 then 3*θ/2 else θ/2
def marcha (θ : ℚ) := if θ≤1/2 then 2*θ else 2*θ/3

theorem conserva (h : Limpia θ) : Limpia (rev θ) := by
  intro n m
  rw [rev]
  split
  · obtain ⟨u,v⟩ := h (n+1) (m+1)
    rw [pow_succ _ (n+1), pow_succ _ m] at u v
    exact ⟨fun e=>u (by linarith),fun e=>v (by linarith)⟩
  · obtain ⟨u,v⟩ := h (n+1) m
    rw [pow_succ _ (n+1)] at u v
    exact ⟨fun e=>u (by linarith),fun e=>v (by linarith)⟩

end CodexBAvocetasDosPuntosQueNuncaSeAlcanzanEntreSi
#print axioms CodexBAvocetasDosPuntosQueNuncaSeAlcanzanEntreSi.impar
#print axioms CodexBAvocetasDosPuntosQueNuncaSeAlcanzanEntreSi.no_cinco
#print axioms CodexBAvocetasDosPuntosQueNuncaSeAlcanzanEntreSi.uno
#print axioms CodexBAvocetasDosPuntosQueNuncaSeAlcanzanEntreSi.quintos
#print axioms CodexBAvocetasDosPuntosQueNuncaSeAlcanzanEntreSi.conserva
