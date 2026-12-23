import CodexBSeisEnlaces327679

/- Codex B · Un plazo común de 45 no limita la longitud de las
   cadenas. Ya en una misma subfamilia del 156507 hacen falta
   distancias arbitrarias para llegar al grupo conocido del 27. -/
namespace CodexBSinRadioDeEncuentro
open Salidas (T iterar)
open CodexBCadenaDeRelevos (cadena)
open CodexBHendidura44 (rama infinitos separa)
open CodexBRedDePlazo (grupo)
attribute [local irreducible] T iterar
variable {D x y i j n k : ℕ}

theorem acota (i x : ℕ) : x≤2^i*iterar i x ∧ iterar i x≤2^i*x := by
  induction i generalizing x with
  | zero => simp [iterar]
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (T x)
    have u : x≤2*T x ∧ T x≤2*x := by rw [T];split <;> omega
    rw [iterar,pow_succ',mul_assoc,mul_assoc]
    exact ⟨u.1.trans (Nat.mul_le_mul_left 2 a),
      b.trans (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ u.2)⟩

theorem razon (h : iterar i x=iterar j y) : x≤2^(i+j)*y := by
  rw [pow_add,mul_assoc]
  exact (acota i x).1.trans (Nat.mul_le_mul_left _ (h ▸ (acota j y).2))

theorem radio (g : cadena D n x y) (l : n≤ k) : x≤2^((k+1)*D)*y := by
  cases n with
  | zero =>
    rw [cadena] at g
    rw [g]
    simpa using Nat.mul_le_mul_right y (show 1≤2^((k+1)*D) from Nat.pow_pos (by decide))
  | succ n =>
    obtain ⟨i,j,t,f⟩ := CodexBDistanciaDeLaRed.extremos g
    have u := t.trans (Nat.mul_le_mul_right D (by omega : n+2≤ k+1))
    exact (razon f).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) u))

theorem arbitraria (k : ℕ) : ∃ m, grupo 45 (rama m) 27 ∧
    ∀ n≤ k, ¬cadena 45 n (rama m) 27 := by
  obtain ⟨m,l,g⟩ := infinitos (2^((k+1)*45)*27)
  refine ⟨m,g,fun n b e=>?_⟩
  have a : m≤ rama m := by unfold rama CodexBArranque.P;omega
  exact (l.trans_le a).not_ge (radio e b)

end CodexBSinRadioDeEncuentro
#print axioms CodexBSinRadioDeEncuentro.razon
#print axioms CodexBSinRadioDeEncuentro.radio
#print axioms CodexBSinRadioDeEncuentro.arbitraria
