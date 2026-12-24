import CodexBAvocetasUnaSolaPotenciaDeDos

/- Codex B · R765 · Avocetas. Entre uno y tres, con a lo sumo un dos y potencias de tres, sólo caben tres medios y dos. -/
namespace CodexBAvocetasLasDosRazonesRestantes
open CodexBAvocetasUnaSolaPotenciaDeDos (Razon uno)
variable {x y a b : ℕ}

theorem mayor (e : 3^a*x=3^b*y) (t : b≤a) :
    y=x ∨ y=3*x ∨ (9*x≤y ∧ 3∣y) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
  rw [pow_add,mul_assoc] at e
  have u := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^b) e
  rcases k with _|(_|k)
  · left
    simpa using u.symm
  · exact Or.inr (Or.inl u.symm)
  right
  right
  rw [←u]
  exact ⟨Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3)
    (by omega : 2≤k+2)),dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _⟩

theorem opciones (e : 3^a*x=3^b*y) :
    y=x ∨ y=3*x ∨ x=3*y ∨ 9*x≤y ∨ 9*y≤x := by
  rcases le_total b a with t|t
  · have := mayor e t
    omega
  have := mayor e.symm t
  omega

theorem unidad (e : 3^a*x=3^b*y) (f : ¬3∣y) : y≤x := by
  rcases le_total b a with t|t
  · have := mayor e t
    omega
  have := mayor e.symm t
  omega

theorem cortas (l : ¬4∣x) (h : ¬4∣y) (r : Razon x y) (u : x<y) (v : y<3*x) :
    2*y=3*x ∨ y=2*x := by
  obtain ⟨a,b,e|e|e⟩ := uno l h r <;> have := opciones e <;> omega

theorem sin_tres (l : ¬4∣x) (h : ¬4∣y) (r : Razon x y) (f : ¬3∣y) : y≤2*x := by
  obtain ⟨a,b,e|e|e⟩ := uno l h r
  · have := unidad e f;omega
  · exact unidad e f
  have := unidad e (by omega)
  omega

end CodexBAvocetasLasDosRazonesRestantes
#print axioms CodexBAvocetasLasDosRazonesRestantes.mayor
#print axioms CodexBAvocetasLasDosRazonesRestantes.opciones
#print axioms CodexBAvocetasLasDosRazonesRestantes.unidad
#print axioms CodexBAvocetasLasDosRazonesRestantes.cortas
#print axioms CodexBAvocetasLasDosRazonesRestantes.sin_tres
