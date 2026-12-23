import CodexBCifrasMargen

/- Codex B · El margen mínimo B sobre todas las reuniones de x con z
   se distingue comparando 10^B con potencias de x. Cada enunciado
   Casi es relativo a la clase de z en cada progresión. -/
namespace CodexBTresBandas
open CodexBTricotomiaMargen CodexBMargenMinimo CodexBCifrasMargen
open CodexBCasiEnClase IgualdadIdentitaria
open CodexBEntrada (Repite)
variable {z : ℕ}

def corta (z x : ℕ) := 10^minimo z x<x
def media (z x : ℕ) := x<10^minimo z x ∧ 10^minimo z x<x^2
def larga (z x : ℕ) := x^16<10^minimo z x ∧ 10^minimo z x<x^17

theorem raiz (v : 0<z) (g : Identicos z 1) : Casi z (corta z) := by
  have f := bajo (CodexBEscalaCiclo.uno v g) limites.1
  simp only [pow_one] at f
  exact f

theorem ciclo (v : 0<z) (p : Repite z) (g : ¬Identicos z 1) : Casi z (media z) := by
  obtain ⟨_,t,u,h⟩ := otro v p g
  have a := sobre t (limites.2.1.trans u)
  have b := bajo t (h.trans limites.2.2.1)
  simp only [pow_one] at a
  exact a.y b

theorem libre (p : ¬Repite z) : Casi z (larga z) :=
  (sobre (fuga_tasa p) limites.2.2.2.1).y (bajo (fuga_tasa p) limites.2.2.2.2)

theorem excluye (v : 0<z) (g : ¬Identicos z 1) :
    Casi z (fun x=>x<10^minimo z x) := by
  by_cases q : Repite z
  · exact (ciclo v q g).para fun _ _ r=>r.1
  simpa only [pow_one] using (sobre (fuga_tasa q) (k:=1) (by linarith [limites.2.1]))

theorem una (v : 0<z) : Casi z (corta z) ↔ Identicos z 1 := by
  refine ⟨fun h=>?_,raiz v⟩
  by_contra f
  exact incompatible v h (excluye v f) (fun _ _ a b=>b.not_ge (le_of_lt a))

theorem dos (v : 0<z) : Casi z (media z) ↔ Repite z ∧ ¬Identicos z 1 := by
  refine ⟨fun h=>⟨?_,?_⟩,fun a=>ciclo v a.1 a.2⟩
  · by_contra f
    exact incompatible v h (libre f) fun x k a b=>
      b.1.not_ge (a.2.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  intro g
  exact incompatible v h (raiz v g) fun _ _ a b=>a.1.not_ge (le_of_lt b)

theorem tres (v : 0<z) : Casi z (larga z) ↔ ¬Repite z := by
  refine ⟨fun h p=>?_,libre⟩
  by_cases g : Identicos z 1
  · exact incompatible v h (raiz v g) fun _ k a b=>
      a.1.not_ge ((le_of_lt b).trans (Nat.le_self_pow (by decide) _))
  exact incompatible v h (ciclo v p g) fun _ k a b=>
    a.1.not_ge (b.2.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))

theorem criterio : Collatz ↔ ∀ z, 0<z → Casi z (corta z) :=
  forall_congr' fun z=>forall_congr' fun h=> (llega_a_1_iff z).trans (una h).symm

end CodexBTresBandas
#print axioms CodexBTresBandas.una
#print axioms CodexBTresBandas.dos
#print axioms CodexBTresBandas.tres
#print axioms CodexBTresBandas.criterio
