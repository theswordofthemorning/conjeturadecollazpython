import CodexBAvocetasDecisionDeUnDesfase

/- Codex B · R727 · Avocetas. Todo bloque de 2^w índices de la fila contiene un viajero con al menos w impares en cuanto se han dado w más uno pasos. -/
namespace CodexBAvocetasUnaColumnaDePesoAlto
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasFilaDeUves (V)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {w x j : ℕ}

theorem posicion (w i : ℕ) : ∃ a<2^w, 2^w∣5+9*(i+a) := by
  induction w with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ w ih =>
    obtain ⟨a,l,k,h⟩ := ih
    rw [pow_succ]
    rcases Nat.mod_two_eq_zero_or_one k with b|b
    · exact ⟨a,by omega,k/2,by rw [h,mul_assoc,show 2*(k/2)=k by omega]⟩
    exact ⟨a+2^w,by omega,(k+9)/2,by
      rw [mul_assoc,show 2*((k+9)/2)=k+9 by omega,mul_add (2^w)]
      omega⟩

theorem unos (l : 2^w∣x+1) : peso w x=w := by
  induction w generalizing x with
  | zero => simp [peso]
  | succ w ih =>
    obtain ⟨k,h⟩ := l
    rw [pow_succ',mul_assoc] at h
    have f : x%2=1 := by omega
    have b : 2^w∣T x+1 := by
      refine ⟨3*k,?_⟩
      rw [T,ite_eq_right (by omega),mul_left_comm]
      omega
    rw [peso,f,ih b]
    omega

theorem pesa (t : w+1≤j) (i : ℕ) : ∃ a<2^w, w≤peso j (V (i+a)) := by
  obtain ⟨a,h,f⟩ := posicion w i
  have b : T (V (i+a))=4+9*(i+a) := by
    unfold T V CodexBTodasLasClasesEnCadaLinea.linea
    split <;> omega
  have u : 2^w∣T (V (i+a))+1 := by rw [b,show 4+9*(i+a)+1=5+9*(i+a) by omega];exact f
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
  refine ⟨a,h,?_⟩
  rw [Cota.sumaPeso,peso,unos u]
  omega

theorem unidad (j i : ℕ) : iterar j (V i)%3≠0 := by
  induction j with
  | zero => rw [iterar,V,CodexBTodasLasClasesEnCadaLinea.linea];omega
  | succ j ih =>
    rw [Salidas.sumar,show ∀ t, iterar 1 t=T t by intro t;simp [iterar]]
    unfold T
    split <;> omega

end CodexBAvocetasUnaColumnaDePesoAlto
#print axioms CodexBAvocetasUnaColumnaDePesoAlto.posicion
#print axioms CodexBAvocetasUnaColumnaDePesoAlto.unos
#print axioms CodexBAvocetasUnaColumnaDePesoAlto.pesa
#print axioms CodexBAvocetasUnaColumnaDePesoAlto.unidad
