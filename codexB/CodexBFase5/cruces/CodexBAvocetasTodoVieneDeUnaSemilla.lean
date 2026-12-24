import CodexBAvocetasLasOperacionesDelCatalogo

/- Codex B · R761 · Avocetas. Todo recorrido admite una reducción a una semilla con la misma llegada y el mismo peso. La reconstrucción devuelve la fecha y el índice originales. -/
namespace CodexBAvocetasTodoVieneDeUnaSemilla
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuentaDeUnaFibra (base miembro primero)
open CodexBAvocetasPeriodoDeUnDestino (periodo)
open CodexBAvocetasInsertarPares
open CodexBAvocetasApareceUnTramoRecortable (limite recorta)
open CodexBAvocetasRecortarElIndice (reduce)
open CodexBAvocetasLasOperacionesDelCatalogo
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {w y j i W : ℕ}

theorem genera (e : Trazo j w (base i) y) (l : w≤W) :
    ∃ k<limite W, ∃ b, Trazo k w (base b) y ∧
      ∃ a : List ℕ, a.length≤j ∧ aplica a k b=(j,i) := by
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    rcases lt_or_ge j (limite W) with h|h
    · exact ⟨j,h,i,e,[],Nat.zero_le _,rfl⟩
    obtain ⟨t,q⟩ := recorta (e.2.le.trans l) h
    obtain ⟨s,r⟩ := inversa q
    have u : Trazo (j-ancho t i) w (base (reduce t i)) y :=
      (una w y t (j-ancho t i,reduce t i)).mp (by rw [r];exact e)
    obtain ⟨k,p,b,d,a,f,m⟩ := ih _ s u
    refine ⟨k,p,b,d,t::a,by rw [List.length_cons];omega,?_⟩
    change mete t (aplica a k b)=(j,i)
    rw [m,r]

theorem fijo (l : w≤W) (j i y : ℕ) :
    Trazo j w (base i) y ↔
    ∃ k<limite W, ∃ b, Trazo k w (base b) y ∧ ∃ a, aplica a k b=(j,i) := by
  constructor
  · intro e
    obtain ⟨k,p,b,d,a,_,m⟩ := genera e l
    exact ⟨k,p,b,d,a,m⟩
  rintro ⟨k,p,b,d,a,m⟩
  have v := (todas a k b w y).mpr d
  rw [m] at v
  exact v

end CodexBAvocetasTodoVieneDeUnaSemilla
#print axioms CodexBAvocetasTodoVieneDeUnaSemilla.genera
#print axioms CodexBAvocetasTodoVieneDeUnaSemilla.fijo
