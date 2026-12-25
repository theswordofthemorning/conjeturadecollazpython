import CodexBAvocetasLosDosMapasSeEstabilizanPorSeparado

/- Codex B · R2129 · Avocetas. Cuando hay una regla en la primera
fila y otra en la primera columna, una cola aritmética conserva
cada uno de los dos planos completos. -/
namespace CodexBAvocetasDosExtremosFijanLosDosPlanos
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (divide positivo unica_todos)
open CodexBAvocetasLosDosMapasSeEstabilizanPorSeparado (Pareja caja)

def Estables (x F V : ℕ) :=
  ∀s J U,16≤J → 2≤U → Pareja x (x+modulo F V*s) J U

variable {x F V M J U j u : ℕ}

theorem ambas (h : Unica x j u) (t : j≤J) (l : u≤U) (g : modulo j u ∣ M) :
    Pareja x (x+M) J U := by
  have a := positivo h t l g
  have b := positivo h t l (dvd_zero _)
  rw [add_zero] at b
  exact ⟨iff_of_true (unica_todos a) (unica_todos b),iff_of_true a b⟩

theorem planos (p : 16≤F) (l : 2≤V) (a : Unica x 16 V) (b : Unica x F 2) :
    ∃t,Estables (x+modulo F V*t) F V := by
  obtain ⟨t,c⟩ := caja x F V
  refine ⟨t,fun s J U j u=>?_⟩
  by_cases h : J≤F
  · by_cases f : U≤V
    · exact c s J U h f
    have d := divide p (le_refl V)
    exact ambas (positivo a le_rfl le_rfl (dvd_mul_of_dvd_left d t)) j
      (le_of_not_ge f) (dvd_mul_of_dvd_left d s)
  have d := divide (le_refl F) l
  exact ambas (positivo b le_rfl le_rfl (dvd_mul_of_dvd_left d t))
    (le_of_not_ge h) u (dvd_mul_of_dvd_left d s)

end CodexBAvocetasDosExtremosFijanLosDosPlanos
#print axioms CodexBAvocetasDosExtremosFijanLosDosPlanos.ambas
#print axioms CodexBAvocetasDosExtremosFijanLosDosPlanos.planos
