import CodexBAvocetasSeisConteosSeguidos

/- Codex B · R797 · Avocetas. Descomposición exacta de un recorrido de peso positivo en su primer impar y el recorrido restante. Incluye el recíproco de la ecuación. -/
namespace CodexBAvocetasLaFechaDelPrimerImpar
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuatroPorImpar (ceros)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b x y z j w : ℕ}

theorem abre (h : 3*x+2^a=2^(a+1)*z) : Trazo (a+1) 1 x z := by
  induction a generalizing x with
  | zero =>
    rw [Trazo,iterar,iterar,peso,peso,T]
    split <;> omega
  | succ a ih =>
    rw [pow_succ' _ (a+1),pow_succ' _ a,mul_assoc] at h
    have f : x%2=0 := by omega
    have e : T x=x/2 := by rw [T,ite_eq_left f]
    obtain ⟨u,v⟩ := ih (x:=x/2) (by rw [pow_succ'];omega)
    rw [Trazo,iterar,peso,f,e,u,v,zero_add]
    exact ⟨rfl,rfl⟩

theorem separa (t : Trazo j (w+1) x y) :
    ∃ a b z, j=a+1+b ∧ 3*x+2^a=2^(a+1)*z ∧ Trazo b w z y := by
  induction j generalizing x with
  | zero => have h := t.2;rw [peso] at h;omega
  | succ j ih =>
    rw [Trazo,iterar,peso] at t
    rcases Nat.mod_two_eq_zero_or_one x with f|f
    · obtain ⟨a,b,z,k,e,r⟩ := ih (x:=T x) ⟨t.1,by omega⟩
      rw [T,ite_eq_left f] at e
      refine ⟨a+1,b,z,by omega,?_,r⟩
      rw [pow_succ' _ (a+1),mul_assoc,pow_succ' _ a,mul_assoc 2 (2^a) z]
      rw [pow_succ' _ a,mul_assoc] at e
      omega
    refine ⟨0,j,T x,by omega,?_,t.1,by omega⟩
    rw [T,ite_eq_right (by omega)]
    omega

theorem cierra (e : 3*x+2^a=2^(a+1)*z) (t : Trazo b w z y) :
    Trazo (a+1+b) (w+1) x y := by
  rw [add_comm w 1]
  exact junta (abre e) t

end CodexBAvocetasLaFechaDelPrimerImpar
#print axioms CodexBAvocetasLaFechaDelPrimerImpar.abre
#print axioms CodexBAvocetasLaFechaDelPrimerImpar.separa
#print axioms CodexBAvocetasLaFechaDelPrimerImpar.cierra
