import CodexBMaximo

/- Codex B · Una bajada del máximo exige un cruce en todos los destinos
   que lo realizaban. La rama rival gana en el reloj corto. -/
namespace CodexBCruce
open Salidas Reinicios Cota PrecioCamino PrecioInverso CodexBFijo CodexBRelevo
open CodexBTransporteInverso CodexBMaximo IgualdadIdentitaria
variable {x y z d q : ℕ} {w r : ℚ}

def Rama (d y : ℕ) := 3^(y%2)*minimo d y

def Rival (d y z : ℕ) : Prop := T z=T y ∧ z≠y ∧ Rama d z < Rama d y

def Cruce (d y : ℕ) : Prop := y=4 ∨ ∃ z, Rival d y z

/-- Dos entradas distintas del atajo dan una V clásica verdadera. -/
theorem vertice (e : T z=T y) (n : z≠y) :
    ∃ k, (z=2*k+1 ∧ y=6*k+4 ∨ y=2*k+1 ∧ z=6*k+4) ∧
      IgualdadIdentitaria.paso (2*k+1)=6*k+4 ∧
      IgualdadIdentitaria.paso (2*(6*k+4))=6*k+4 ∧ 2*T y=6*k+4 := by
  unfold T at e
  by_cases p : y%2=0
  · refine ⟨z/2,?_⟩
    unfold T IgualdadIdentitaria.paso
    split_ifs at * <;> omega
  · refine ⟨y/2,?_⟩
    unfold T IgualdadIdentitaria.paso
    split_ifs at * <;> omega

theorem hay_otra (d y : ℕ) :
    (∃ z, Rival d y z) ↔ minimo (d+1) (T y)<Rama d y := by
  constructor
  · rintro ⟨z,e,_,h⟩
    have v := PrecioInverso.paso d z
    rw [e] at v
    exact v.trans_lt h
  · intro h
    obtain ⟨z,e,f⟩ := anterior d (T y)
    have g : Rama d z<Rama d y := by rw [f] at h;exact h
    exact ⟨z,e,fun p => (lt_irrefl (Rama d y)) (p ▸ g),g⟩

/-- Al prolongar se dispone del viejo precio por la misma rama en ambos
    relojes. Si el corto conserva su precio la ventaja no puede bajar. -/
theorem conserva (hy : 3≤y) (h : ¬Cruce d y) :
    3≤T y ∧ Factor d y≤Factor (d+1) (T y) := by
  have t : 3≤T y := by
    have u : y≠4 := fun e => h (Or.inl e)
    unfold T
    split <;> omega
  have f : minimo (d+1) (T y)=3^(y%2)*minimo d y := by
    apply le_antisymm (PrecioInverso.paso _ _)
    exact le_of_not_gt (fun g => h (Or.inr ((hay_otra d y).mpr g)))
  have g := PrecioInverso.paso (d+1) y
  refine ⟨t,?_⟩
  have v := positivo (d+1) (show 0<y by omega)
  have j := positivo (d+2) (show 0<T y by omega)
  unfold Factor
  rw [div_le_div_iff₀ (by positivity) (by positivity),f,Nat.cast_mul]
  have k : (minimo (d+1+1) (T y) : ℚ) ≤ (3^(y%2) : ℕ)*(minimo (d+1) y : ℚ) := by
    exact_mod_cast g
  linarith only [mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℚ) (minimo d y))]

/-- Recíprocamente, escoger la rama por la que entra el ganador del
    reloj largo. Si pierde el corto, la desigualdad es estricta. -/
theorem retrocede (hz : 3≤z) (e : T y=z) (f : minimo (d+2) z=Rama (d+1) y) :
    3≤y ∧ Factor (d+1) z≤Factor d y ∧
      (Cruce d y → Factor (d+1) z<Factor d y) := by
  subst z
  have hy := previo hz
  have a := positivo (d+1) (show 0<y by omega)
  have b := positivo (d+2) (show 0<T y by omega)
  have p : (0:ℚ)<minimo (d+1) y := by positivity
  unfold Rama at f
  refine ⟨hy,?_,?_⟩
  · unfold Factor
    rw [div_le_div_iff₀ (by positivity) (by positivity),f,Nat.cast_mul]
    have m : (minimo (d+1) (T y):ℚ) ≤ (3^(y%2):ℕ)*(minimo d y:ℚ) := by
      exact_mod_cast PrecioInverso.paso d y
    linarith only [mul_le_mul_of_nonneg_right m p.le]
  · rintro (rfl|g)
    · change 3≤2 at hz
      omega
    have l := (hay_otra _ _).mp g
    unfold Rama at l
    have m : (minimo (d+1) (T y):ℚ) < (3^(y%2):ℕ)*(minimo d y:ℚ) := by
      exact_mod_cast l
    unfold Factor
    rw [div_lt_div_iff₀ (by positivity) (by positivity),f,Nat.cast_mul]
    linarith only [mul_lt_mul_of_pos_right m p]

def SeCruzan (d : ℕ) : Prop :=
  ∀ y, 3≤y → (∀ z, 3≤z → Factor d z ≤ Factor d y) → Cruce d y

theorem baja_iff (c : Cima d w) (s : Cima (d+1) r) :
    r<w ↔ SeCruzan d := by
  constructor
  · intro t y hy u
    obtain ⟨a,ha,e⟩ := c.1
    by_contra f
    obtain ⟨h,v⟩ := conserva hy f
    exact t.not_ge (e ▸ (u a ha).trans (v.trans (s.2 _ h)))
  · intro h
    obtain ⟨z,hz,g⟩ := s.1
    obtain ⟨y,e,f⟩ := anterior (d+1) z
    obtain ⟨hy,u,t⟩ := retrocede (d:=d) hz e f
    rw [←g]
    rcases lt_or_eq_of_le (c.2 y hy) with b|b
    · exact u.trans_lt b
    · exact (t (h y hy (fun a ha => (c.2 a ha).trans b.ge))).trans_le b.le

theorem umbral (p : 0<q) (s : Sobre q d y) (g : Bueno (d+1) q) : Cruce d y := by
  by_contra h
  obtain ⟨a,b⟩ := conserva s.1 h
  exact (vacio p).mp g _ ⟨a,s.2.trans_le b⟩

theorem se_cruzan_iff :
    Collatz ↔ ∀ N, ∃ d≥N, SeCruzan d := by
  rw [cambio_sin_fin]
  constructor
  · intro h N
    obtain ⟨d,g,w,r,c,s,f⟩ := h N
    exact ⟨d,g,(baja_iff c s).mp f⟩
  · intro h N
    obtain ⟨d,g,t⟩ := h N
    obtain ⟨w,c⟩ := CodexBMaximo.existe d
    obtain ⟨r,s⟩ := CodexBMaximo.existe (d+1)
    exact ⟨d,g,w,r,c,s,(baja_iff c s).mpr t⟩

end CodexBCruce

#print axioms CodexBCruce.vertice
#print axioms CodexBCruce.hay_otra
#print axioms CodexBCruce.baja_iff
#print axioms CodexBCruce.umbral
#print axioms CodexBCruce.se_cruzan_iff
