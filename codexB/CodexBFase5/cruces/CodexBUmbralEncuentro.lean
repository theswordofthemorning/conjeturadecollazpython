import CodexBRelojDelUno

/- Codex B · Elegir un umbral que tienda a infinito lo bastante despacio.
   Cada destino menor que él y de la clase de z tiene una reunión con z
   que cuesta poco en las dos fechas. No se afirma efectividad. -/
namespace CodexBUmbralEncuentro
open Filter Topology Finset Real CodexBClaseComun Salidas
open scoped Classical
noncomputable section
variable {z i x : ℕ} {ε : ℝ}

def Breve (z : ℕ) (B : ℝ) (i : ℕ) :=
  (i:ℝ)≤B ∧ (Clase z i → ∃ a b, iterar a i=iterar b z ∧ (a:ℝ)≤B ∧ (b:ℝ)≤B)

theorem falta (z : ℕ) (B : ℝ) : ∃ i, ¬Breve z B i := by
  obtain ⟨n,t⟩ := exists_nat_gt B
  exact ⟨n,fun g=>t.not_ge g.1⟩

def primero (z : ℕ) (B : ℝ) := Nat.find (falta z B)

def umbral (z : ℕ) (ε : ℝ) (x : ℕ) : ℝ :=
  min (x:ℝ) (primero z (ε*log x):ℝ)

theorem antes (t : (i:ℝ)<umbral z ε x) :
    Breve z (ε*log x) i := by
  have g : i<primero z (ε*log x) := by exact_mod_cast (lt_min_iff.mp t).2
  exact not_not.mp (Nat.find_min (falta z _) g)

theorem bajo (z x : ℕ) (p : 0<ε) : umbral z ε x≤ε*log x+1 := by
  apply (min_le_right _ _).trans
  generalize h : primero z (ε*log x)=k
  cases k with
  | zero =>
    have := mul_nonneg p.le (log_natCast_nonneg x)
    simpa using (show (0:ℝ)≤ε*log x+1 by linarith)
  | succ k =>
    have g : k<primero z (ε*log x) := by omega
    have q := not_not.mp (Nat.find_min (falta z _) g)
    rw [Nat.cast_succ]
    exact add_le_add_left q.1 _

theorem sube (p : 0<ε) : Tendsto (fun n:ℕ=>ε*log n) atTop atTop :=
  Tendsto.const_mul_atTop p (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem cada (z i : ℕ) (p : 0<ε) : ∀ᶠ x : ℕ in atTop, Breve z (ε*log x) i := by
  have e := (sube p).eventually (eventually_ge_atTop (i:ℝ))
  by_cases q : Clase z i
  · obtain ⟨a,b,t⟩ := (CodexBIdentidad.shortcut _ _).mp q
    filter_upwards [e,(sube p).eventually (eventually_ge_atTop (a:ℝ)),
      (sube p).eventually (eventually_ge_atTop (b:ℝ))] with n f g h
    exact ⟨f,fun _=>⟨a,b,t,g,h⟩⟩
  filter_upwards [e] with n f
  exact ⟨f,fun w=>(q w).elim⟩

theorem crece (z : ℕ) (p : 0<ε) : Tendsto (umbral z ε) atTop atTop := by
  have a : Tendsto (fun n:ℕ=>primero z (ε*log n)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    have u : ∀ᶠ x : ℕ in atTop, ∀ i ∈ range k, Breve z (ε*log x) i :=
      (Finset.eventually_all _).mpr (fun i _=>cada z i p)
    filter_upwards [u] with n f
    by_contra! q
    exact (Nat.find_spec (falta z _)) (f _ (mem_range.mpr q))
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (eventually_ge_atTop B),
    (tendsto_natCast_atTop_atTop.comp a).eventually (eventually_ge_atTop B)] with n f g
  exact le_min f g

end
end CodexBUmbralEncuentro
#print axioms CodexBUmbralEncuentro.antes
#print axioms CodexBUmbralEncuentro.bajo
#print axioms CodexBUmbralEncuentro.crece
