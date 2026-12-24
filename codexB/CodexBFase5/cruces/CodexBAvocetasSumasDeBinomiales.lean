import CodexBAvocetasPeriodoDeUnDestino

/- Codex B · R741 · Avocetas. Una suma de binomiales con coeficientes naturales se integra mediante la regla de Pascal. El grado aumenta a lo sumo en uno. -/
namespace CodexBAvocetasSumasDeBinomiales
open Finset

def valor (d : ℕ) (c : ℕ → ℕ) (t : ℕ) := ∑ k ∈ range (d+1),c k*t.choose k
def Newton (d : ℕ) (f : ℕ → ℕ) := ∃ c, ∀ t, f t=valor d c t

variable {f g : ℕ → ℕ} {d : ℕ}

theorem constante (d a : ℕ) : Newton d (fun _=>a) := by
  refine ⟨fun k=>if k=0 then a else 0,fun t=>?_⟩
  simp [valor]

theorem suma (u : Newton d f) (v : Newton d g) : Newton d (fun t=>f t+g t) := by
  obtain ⟨a,r⟩ := u
  obtain ⟨b,s⟩ := v
  refine ⟨fun k=>a k+b k,fun t=>?_⟩
  simp only [r,s,valor,add_mul,sum_add_distrib]

theorem incrementa (d a t : ℕ) (c : ℕ → ℕ) :
    valor (d+1) (Nat.casesOn · a c) (t+1)=
      valor (d+1) (Nat.casesOn · a c) t+valor d c t := by
  unfold valor
  rw [sum_range_succ',sum_range_succ' (fun k=>Nat.casesOn k a c*t.choose k) (d+1)]
  simp only [Nat.choose_zero_right,Nat.choose_succ_succ',mul_add,sum_add_distrib]
  omega

theorem integra (u : Newton d g) (v : ∀ t, f (t+1)=f t+g t) :
    Newton (d+1) f := by
  obtain ⟨c,h⟩ := u
  refine ⟨(Nat.casesOn · (f 0) c),fun t=>?_⟩
  induction t with
  | zero =>
    rw [valor,sum_range_succ']
    simp [Nat.choose_eq_zero_of_lt]
  | succ t ih => rw [v,h,ih,incrementa]

end CodexBAvocetasSumasDeBinomiales
#print axioms CodexBAvocetasSumasDeBinomiales.constante
#print axioms CodexBAvocetasSumasDeBinomiales.suma
#print axioms CodexBAvocetasSumasDeBinomiales.incrementa
#print axioms CodexBAvocetasSumasDeBinomiales.integra
