import CodexBDescartaPorPadre

/- Codex B · Transporte de la decisión en el índice t de cada
   padre. La prueba de necesidad de las cifras se hace aparte. -/
namespace CodexBPeriodoPorPadre
open CodexBTextoDeUves CodexBFilasDeLectura CodexBRectasDeRed
open CodexBRedDeOmar CodexBArranque CodexBCortesPorPadre CodexBDescartaPorPadre
open CodexBNudoDeV (En dentro)
variable {x w r t u a b d : ℕ}

def Periodo (r d : ℕ) := ∀ t, Minima (P r t) ↔ Minima (P r (t+d))

theorem pasa (p0 : En r x) (h : ¬Minima x)
    (e : x ≡ w [MOD 589824*periodo r]) : ¬Minima w := by
  obtain ⟨y,z,L,K,l,p,q,i,j,k⟩ := criterio.mp h
  rw [p0.2] at i k
  have u := (limites r).1
  have m : inicio L*3^cifras r ∣ 589824*periodo r := by
    rw [inicio,periodo,mul_assoc]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right
      (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left 14 i)) (3^cifras r))
  obtain ⟨v,s,f,g,c,_⟩ := CodexBPeriodoDeRed.traslada p q l (by omega) j k (e.of_dvd m)
  have b : w%589824=r := Eq.trans (Nat.ModEq.of_mul_right _ e).symm p0.2
  apply criterio.mpr
  exact ⟨v,s,L,K,f,g,c,by rwa [b],j,by rwa [b]⟩

theorem congruente (p : Padre r) (e : t ≡ u [MOD periodo r]) :
    Minima (P r t) ↔ Minima (P r u) := by
  have c : P r t ≡ P r u [MOD 589824*periodo r] := (e.mul_left' _).add_left _
  exact not_iff_not.mp ⟨fun h=>pasa (dentro p _) h c,fun h=>pasa (dentro p _) h c.symm⟩

theorem suficiente (p : Padre r) : Periodo r (periodo r) :=
  fun t=>congruente p (Nat.add_mod_right t (periodo r)).symm

theorem reduce (p : Padre r) (t : ℕ) :
    Minima (P r t) ↔ Minima (P r (t%periodo r)) :=
  congruente p (Nat.mod_mod t (periodo r)).symm

theorem multiplo (p : Periodo r a) (h : a∣b) : Periodo r b := by
  obtain ⟨k,rfl⟩ := h
  intro t
  induction k with
  | zero => rw [mul_zero,add_zero]
  | succ k ih =>
    rw [Nat.mul_succ,←add_assoc]
    exact ih.trans (p _)

theorem resto (p : Periodo r a) (q : Periodo r b) : Periodo r (b%a) := by
  have h := multiplo p (dvd_mul_right a (b/a))
  intro t
  have f := h (t+b%a)
  rw [add_assoc,Nat.mod_add_div] at f
  exact (q t).trans f.symm

theorem comun (p : Periodo r a) (q : Periodo r b) : Periodo r (Nat.gcd a b) := by
  induction a,b using Nat.gcd.induction with
  | H0 n => rwa [Nat.gcd_zero_left]
  | H1 m n _ ih => rw [Nat.gcd_rec];exact ih (resto p q) p

theorem testigo (p : En r x) (h : ¬Minima x) (q : Minima (x+589824*d)) :
    ¬Periodo r d := by
  intro f
  apply h
  rw [CodexBNudoDeV.origen p] at q ⊢
  apply (f _).mpr
  rwa [P,mul_add,←add_assoc]

end CodexBPeriodoPorPadre
#print axioms CodexBPeriodoPorPadre.congruente
#print axioms CodexBPeriodoPorPadre.suficiente
#print axioms CodexBPeriodoPorPadre.reduce
#print axioms CodexBPeriodoPorPadre.comun
#print axioms CodexBPeriodoPorPadre.testigo
