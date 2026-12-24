import CodexBAvocetasCuandoBastaUnaLista

/- Codex B · R764 · Avocetas. Si ninguno de los dos enteros es múltiplo de cuatro, al cancelar las potencias de dos queda a lo sumo un factor dos en un solo lado. -/
namespace CodexBAvocetasUnaSolaPotenciaDeDos
variable {x y a b u v : ℕ}

def Razon (x y : ℕ) := ∃ a b u v : ℕ, 2^a*(3^u*x)=2^b*(3^v*y)

theorem cuatro (u : ℕ) (t : ¬4∣x) : ¬4∣3^u*x := by
  have f := Nat.Coprime.pow_left u (by decide : Nat.Coprime 3 4)
  exact fun h=>t (f.symm.dvd_of_dvd_mul_left h)

theorem cancela (t : ¬4∣y) (l : b≤a) (e : 2^a*(3^u*x)=2^b*(3^v*y)) :
    3^u*x=3^v*y ∨ 3^u*(2*x)=3^v*y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,mul_assoc] at e
  have h := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^b) e
  rcases k with _|(_|k)
  · left
    simpa using h
  · right
    rw [mul_left_comm]
    exact h
  · exfalso
    apply cuatro v t
    rw [←h,pow_succ',pow_succ']
    exact ⟨2^k*(3^u*x),by ring⟩

theorem uno (l : ¬4∣x) (h : ¬4∣y) (r : Razon x y) :
    ∃ u v : ℕ, 3^u*x=3^v*y ∨ 3^u*(2*x)=3^v*y ∨ 3^u*x=3^v*(2*y) := by
  obtain ⟨a,b,u,v,e⟩ := r
  refine ⟨u,v,?_⟩
  rcases le_total b a with p|p
  · rcases cancela h p e with f|f
    · exact Or.inl f
    exact Or.inr (Or.inl f)
  rcases cancela l p e.symm with f|f
  · exact Or.inl f.symm
  exact Or.inr (Or.inr f.symm)

end CodexBAvocetasUnaSolaPotenciaDeDos
#print axioms CodexBAvocetasUnaSolaPotenciaDeDos.cuatro
#print axioms CodexBAvocetasUnaSolaPotenciaDeDos.cancela
#print axioms CodexBAvocetasUnaSolaPotenciaDeDos.uno
