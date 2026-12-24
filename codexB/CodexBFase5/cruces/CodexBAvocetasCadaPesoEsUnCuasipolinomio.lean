import CodexBAvocetasDeterminarElConteo

/- Codex B · R743 · Avocetas. Al dar una vuelta entera, la rama de sólo pares reproduce el conteo anterior. Las restantes ramas aportan una diferencia de grado menor. -/
namespace CodexBAvocetasCadaPesoEsUnCuasipolinomio
open CodexBAvocetasCuentaDeUnaFibra (cuenta)
open CodexBAvocetasDosSumandos (nada dos)
open CodexBAvocetasPeriodoDeUnDestino (periodo giro)
open CodexBAvocetasSumasDeBinomiales (Newton constante suma integra)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Ley (w P : ℕ) := ∀ j y, Newton w (fun t=>cuenta (j+t*P) w y)

variable {w W P : ℕ}

theorem diferencia (h : Ley w P) (j m y : ℕ) :
    ∃ f, Newton w f ∧ ∀ t,
      cuenta (j+t*P+m) (w+1) y=cuenta (j+t*P) (w+1) (2^m*y)+f t := by
  induction m generalizing y with
  | zero => exact ⟨_,constante w 0,fun t=>by simp⟩
  | succ m ih =>
    obtain ⟨f,b,a⟩ := ih (2*y)
    by_cases u : y%3=2
    · refine ⟨_,suma b (h (j+m) ((2*y-1)/3)),fun t=>?_⟩
      rw [←add_assoc,dos,ite_eq_left u,a,pow_succ,mul_assoc,add_right_comm j (t*P) m,
        add_assoc]
    refine ⟨f,b,fun t=>?_⟩
    rw [←add_assoc,dos,ite_eq_right u,add_zero,a,pow_succ,mul_assoc]

theorem solo (j m y : ℕ) : cuenta (j+m) 0 y=cuenta j 0 (2^m*y) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih => rw [←add_assoc,nada,ih,pow_succ,mul_assoc]

theorem ley (l : w≤W) : Ley w (periodo W) := by
  induction w with
  | zero =>
    intro j y
    have e : ∀ t, cuenta (j+t*periodo W) 0 y=cuenta j 0 y := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.succ_mul,←add_assoc,solo _ (periodo W),giro l,ih]
    simp only [e]
    exact constante _ _
  | succ w ih =>
    intro j y
    obtain ⟨f,b,a⟩ := diferencia (ih (by omega)) j (periodo W) y
    refine integra b fun t=>?_
    rw [Nat.succ_mul,←add_assoc,a,giro l]

end CodexBAvocetasCadaPesoEsUnCuasipolinomio
#print axioms CodexBAvocetasCadaPesoEsUnCuasipolinomio.diferencia
#print axioms CodexBAvocetasCadaPesoEsUnCuasipolinomio.solo
#print axioms CodexBAvocetasCadaPesoEsUnCuasipolinomio.ley
