import CodexBAvocetasSeisFechasSinImpares

/- Codex B · R733 · Avocetas. La tabla para los pesos pequeños examina un candidato por resto. En peso cero también se contrasta la fase del reloj. -/
namespace CodexBAvocetasLaParteBaja
open CodexBAvocetasUnBloqueDecide (pesoMinimo)
open CodexBAvocetasUnCandidato (prueba correcto candidato fijo)
open CodexBAvocetasCambioDeExponente (Admisible)
open CodexBAvocetasSeisFechasSinImpares (fase)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

abbrev Dato (g M p q w y : ℕ) := Admisible (g+5) (2^g*18) M p q w y
def Permitido (g M p q j w : ℕ) := ∃ y, Dato g M p q w y ∧ (0<w ∨ fase j y)

def bajo (g M p q j w : ℕ) :=
  (List.range (2^(g+5))).any fun r =>
    prueba (g+5) (2^g*18) M p q r (3^w) &&
    decide (0<w ∨ (2^(j%6)*candidato (g+5) (2^g*18) p q r (3^w))%9=8)

def previa (g M p q j : ℕ) :=
  (List.range (pesoMinimo g M)).any (bajo g M p q j)

theorem uno (g M p q j w : ℕ) : bajo g M p q j w=true ↔ Permitido g M p q j w := by
  have l : 0<g+5 := by omega
  simp only [bajo,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,correcto l]
  constructor
  · rintro ⟨r,_,⟨y,t,e⟩,f⟩
    rw [fijo l t e] at f
    exact ⟨y,t,f⟩
  rintro ⟨y,t,f⟩
  exact ⟨_,Nat.mod_lt _ (by positivity),⟨y,t,rfl⟩,by rw [fijo l t rfl];exact f⟩

theorem todos (g M p q j : ℕ) :
    previa g M p q j=true ↔ ∃ w<pesoMinimo g M, Permitido g M p q j w := by
  simp only [previa,List.any_eq_true,List.mem_range,uno]

theorem vuelve (g M p q j : ℕ) : previa g M p q (j+6)=previa g M p q j := by
  have h : bajo g M p q (j+6)=bajo g M p q j := by
    funext w
    rw [bajo,bajo,Nat.add_mod_right]
  rw [previa,previa,h]

end CodexBAvocetasLaParteBaja
#print axioms CodexBAvocetasLaParteBaja.uno
#print axioms CodexBAvocetasLaParteBaja.todos
#print axioms CodexBAvocetasLaParteBaja.vuelve
