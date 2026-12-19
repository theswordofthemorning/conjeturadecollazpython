import Level.Count.Lift.LiftBridge

/-!
  Adaptación de LiftReplay y LiftBridge de R. Banthia (licencia en ../banthia).
  Se conserva el certificado entero con los dos perfiles. El coste de partida
  se fija en la primera fila usada, sin imponer un origen no negativo en k=0.
-/
namespace Ratón.Reloj
open CollatzLocal.Narrow CollatzLocal.Narrow.LiftReplay

variable {s : Chart} {G F : Finset ℕ} {q k h T K B D u v l a w e : ℕ}

/-- Primera fila h con coste T. La resta es exacta desde h−2 si T ≥ 374. -/
def precio (h T k : ℕ) := T + 187*k - 187*h

def Celda (G : Finset ℕ) (h T q k e : ℕ) :=
  Deficit G q (odds k) (precio h T k + 107*pos e) (value e)

def Fila (G : Finset ℕ) (h T q k a : ℕ) :=
  ∀ j, j < size a → Celda G h T q k (cell a j)

theorem referencia (ha : Fila G h T q k a) (j : ℕ) :
    Celda G h T q k (cell a j) := by
  by_cases hj : j < size a
  · exact ha j hj
  rw [cell, ite_eq_right hj]
  exact Deficit.zero _ _ _ _

theorem entradas {p : Profile} (ha : Fila G h T q k a) (hq : 0 < q)
    (hf : Fits p a w B) :
    Previous G q (odds k) (precio h T k) B p (oldValue a w) := by
  intro j hj
  have ht : atCost p a w B j := by
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hf
    interval_cases j <;> assumption
  unfold atCost at ht
  have he : Celda G h T q k (old a w j) := referencia ha _
  refine ⟨by omega, Deficit.mono he hq ?_ le_rfl⟩
  unfold Profile.cost
  omega

theorem antes {i : ℕ} (hi : i ≤ 1) (hu : Fila G h T q (k-1) u)
    (hv : Fila G h T q (k-2) v) :
    Fila G h T q (k-(1+i)) (earlier i u v) := by
  interval_cases i
  · exact hu
  exact hv

structure Inicio (s : Chart) (G F : Finset ℕ) (h T : ℕ) : Prop where
  minimo : 2 ≤ h
  holgura : 374 ≤ T
  base : Deficit G 600 (odds h) T s.seed
  paso : LiftLoss G F 600 1800 512
  corta : Laws s G 600
  larga : Laws s F 2400

theorem calculo (hq : 0 < q) (hk : h ≤ k) (ht : 374 ≤ T)
    (ley : Laws s G q) (hu : Fila G h T q (k-1) u) (hv : Fila G h T q (k-2) v)
    (prueba : mixedTest s q k u v e w = true) : Celda G h T q k e := by
  simp only [mixedTest, Bool.and_eq_true, decide_eq_true_eq] at prueba
  obtain ⟨⟨ha, hi, _, hb, hm, hw, hf⟩, paso⟩ := prueba
  have prev := entradas (antes hi hu hv) hq hf
  let p := s.data.profile (which w)
  have hr : p.nextR (odds (k-(1+p.wide))) = odds k := by
    unfold Profile.nextR odds p
    omega
  have hc : p.nextC (precio h T (k-(1+p.wide))) (pos e-p.wide) =
      precio h T k + 107*pos e := by
    unfold Profile.nextC precio p
    omega
  unfold Celda
  rw [← hr, ← hc]
  split at paso
  · simp only [decide_eq_true_eq] at paso
    exact failure_step ley.failure ha hm prev paso.1 hw paso.2.1 paso.2.2
  exact reflect_step ley.success ha hm prev hw paso

theorem Inicio.leer (inicio : Inicio s G F h T) (hk : h ≤ k)
    (hq : q = 600 ∨ q = 2400)
    (hu : Fila (targets G F q) h T q (k-1) u)
    (hv : Fila (targets G F q) h T q (k-2) v)
    (hl : Fila G h T 600 k l) (prueba : checkEntry s q k u v l e w = true) :
    Celda (targets G F q) h T q k e := by
  have hm := inicio.minimo
  have ht := inicio.holgura
  unfold checkEntry at prueba
  split at prueba
  · have ley : Laws s (targets G F q) q := by
      rcases hq with rfl | rfl
      · exact inicio.corta
      exact inicio.larga
    exact calculo (by omega) hk ht ley hu hv prueba
  split at prueba
  · simp only [decide_eq_true_eq] at prueba
    have le : w % 8 - 2 ≤ 1 := by omega
    have he : Celda (targets G F q) h T q (k-(1+(w%8-2)))
        (old (earlier (w%8-2) u v) w 0) := referencia (antes le hu hv) _
    exact Deficit.inherit he (by omega) (by unfold odds; omega)
      (by unfold precio odds; omega) prueba.2
  split at prueba
  · simp only [decide_eq_true_eq] at prueba
    obtain ⟨rfl, hb, hd⟩ := prueba
    have he : Celda G h T 600 k (old l w 0) := referencia hl _
    exact Deficit.lift600 he inicio.paso (Nat.add_le_add_left (Nat.mul_le_mul_left 107 hb) _) hd
  simp only [decide_eq_true_eq] at prueba
  obtain ⟨rfl, _, hd⟩ := prueba
  exact inicio.base.inherit (by decide) (by unfold odds; omega) (by unfold precio odds; omega) hd

private theorem obtener {f : ℕ → Bool} {i n : ℕ}
    (hf : allLt f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allLt, Bool.and_eq_true] at hf
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
    · exact hf.1
    exact ih hf.2 hlt

theorem Inicio.fila (inicio : Inicio s G F h T) (hk : h ≤ k)
    (hq : q = 600 ∨ q = 2400)
    (hu : Fila (targets G F q) h T q (k-1) u)
    (hv : Fila (targets G F q) h T q (k-2) v)
    (hl : Fila G h T 600 k l) (prueba : checkLine s q k u v l a w = true) :
    Fila (targets G F q) h T q k a := by
  intro j hj
  unfold checkLine at prueba
  have hp := obtener prueba (show j/64 < size a/64+1 by omega)
  have hc := obtener hp (show j%64 < 64 by omega)
  have he : (decide (size a ≤ j) ||
      checkEntry s q k u v l (cell a j) (bits w (80*j) 80)) = true := by
    simpa only [Nat.div_add_mod] using hc
  rw [Bool.or_eq_true, decide_eq_true_eq] at he
  exact inicio.leer hk hq hu hv hl (he.resolve_left (not_le.mpr hj))

variable {tabla : ℕ → ℕ → ℕ}

theorem verificar (cert : Certified s h K tabla) (inicio : Inicio s G F h T) (hk : k ≤ K) :
    Fila G h T 600 k (tabla 600 k) ∧ Fila F h T 2400 k (tabla 2400 k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hc : Fila G h T 600 k (tabla 600 k) := by
      rcases cert k hk 600 (.inl rfl) with he | ⟨hp, ht, w, hw⟩
      · exact fun j hj => (by omega)
      exact inicio.fila ht (.inl rfl) (ih (k-1) (by omega) (by omega)).1
        (ih (k-2) (by omega) (by omega)).1 (fun j hj => by change j < 0 at hj; omega) hw
    refine ⟨hc, ?_⟩
    rcases cert k hk 2400 (.inr rfl) with he | ⟨hp, ht, w, hw⟩
    · exact fun j hj => (by omega)
    exact inicio.fila ht (.inr rfl) (ih (k-1) (by omega) (by omega)).2
      (ih (k-2) (by omega) (by omega)).2 hc hw

theorem descuento (audit : Audited s h K B D) (inicio : Inicio s G F h T) :
    Deficit F 2400 (odds K) (precio h T K + 107*B) D := by
  obtain ⟨tabla, cert, j, hb, hd⟩ := audit
  exact Deficit.mono (referencia (verificar cert inicio le_rfl).2 j) (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 107 hb) _) hd

end Ratón.Reloj

#print axioms Ratón.Reloj.calculo
#print axioms Ratón.Reloj.Inicio.leer
#print axioms Ratón.Reloj.descuento
