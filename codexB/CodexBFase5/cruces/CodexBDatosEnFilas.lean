import CodexBDatosPeriodicos

/- Codex B · Se permite observar rectas con pasos distintos, sin
   hipótesis de reunión entre ellas, y reunir cualquier cantidad fija
   de observaciones en una sola entrada. -/
namespace CodexBDatosEnFilas
open Finset Filter Topology CodexBPeriodicas CodexBDiscrepancia CodexBDatosPeriodicos
open scoped Classical
variable {α ι : Type} {f : ℕ → α} {u N : ℕ}

theorem fila (P : ℕ → Prop) (r : ℕ) (p : 0<u) (N : ℕ) :
    cuenta (sobre P r u) N ≤ cuenta P (r+u*N) := by
  apply card_le_card_of_injOn (fun i=>r+u*i)
  · intro i h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (mem_range.mp a) p) _),b⟩
  intro i _ j _ e
  exact Nat.eq_of_mul_eq_mul_left p (Nat.add_left_cancel e)

theorem recta (a : Aproximable f) (r u : ℕ) :
    Aproximable (fun i=>f (r+u*i)) := by
  by_cases z : u=0
  · simp only [z,zero_mul,add_zero]
    exact constante _
  have p : 0<u := by omega
  intro ε e
  have q : 0<(r:ℝ)+u := by positivity
  obtain ⟨m,g,h,b,c⟩ := a (ε/(r+u)) (by positivity)
  refine ⟨m,fun i=>g (r+u*i),h,fun _ _ t=>b ((t.mul_left _).add_left _),?_⟩
  obtain ⟨n,d⟩ := eventually_atTop.mp c
  refine eventually_atTop.mpr ⟨n+1,fun N l=>?_⟩
  have w : N≤u*N := Nat.le_mul_of_pos_left _ p
  have t : 0<N := by omega
  have k : r+u*N≤(r+u)*N := by rw [add_mul];exact Nat.add_le_add_right (Nat.le_mul_of_pos_right r t) _
  calc
    _ ≤ (cuenta (dif f g) (r+u*N):ℝ) := Nat.cast_le.mpr (fila _ r p N)
    _ ≤ _ := d (r+u*N) (by omega)
    _ ≤ ε/(r+u)*(((r:ℝ)+u)*N) := mul_le_mul_of_nonneg_left
      (by exact_mod_cast k) (by positivity)
    _ = _ := by rw [←mul_assoc,div_mul_cancel₀ _ q.ne']

theorem vector [Finite ι] (F : ι → ℕ → α) (b : ∀ i, Aproximable (F i)) :
    Aproximable (fun n i=>F i n) := by
  let : Fintype ι := Fintype.ofFinite ι
  let datos (s : Finset ι) (n : ℕ) (i : ι) := if i∈s then F i n else F i 0
  have v (s : Finset ι) : Aproximable (datos s) := by
    induction s using Finset.induction_on with
    | empty =>
      have w : datos ∅=(fun _ i=>F i 0) := by funext n i;simp [datos]
      rw [w]
      exact constante _
    | @insert a s _ ih =>
      let w (x : α) (g : ι → α) (i : ι) := if i=a then x else g i
      have t : datos (insert a s)=(fun n=>w (F a n) (datos s n)) := by
        funext n i
        by_cases e : i=a
        · subst i
          simp [datos,w]
        simp [datos,w,e]
      rw [t]
      exact dos (b a) ih w
  have e : datos univ=(fun n i=>F i n) := by funext n i;simp [datos]
  rw [←e]
  exact v _

theorem conjunto [Finite ι] (a : Aproximable f) (r u : ι → ℕ) :
    Aproximable (fun n i=>f (r i+u i*n)) :=
  vector (fun i n=>f (r i+u i*n)) (fun _=>recta a _ _)

end CodexBDatosEnFilas

#print axioms CodexBDatosEnFilas.recta
#print axioms CodexBDatosEnFilas.vector
#print axioms CodexBDatosEnFilas.conjunto
