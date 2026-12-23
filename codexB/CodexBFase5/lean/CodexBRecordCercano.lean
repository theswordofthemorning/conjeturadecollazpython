import CodexBEstableFranja

/- Codex B · Toda órbita inyectiva tiene récord de pendiente dentro
   de cada intervalo (N,2N−1) a partir de algún N. Se usa el control
   de cola de fase 4 en una sola fecha, antes de variar N. -/
namespace CodexBRecordCercano
open Salidas Reinicios CodexBRecordPrecio CodexBPrecioOrbita CodexBPrimerRecord
variable {x y N C i j a : ℕ}

def Ajustada (x : ℕ) :=
  ∀ i, 7*2^i*iterar i x≤8*3^peso i x*x

theorem cola (p : 0<x) (h : Function.Injective (fun i=>iterar i x)) :
    ∃ a, Ajustada (iterar a x) := by
  obtain ⟨a,u⟩ := lejos h (32^(9280*8))
  refine ⟨a,?_⟩
  intro i
  have m : PrimeraAfin.Inicial i (iterar a x) := by
    intro g t e
    rw [←sumar,←sumar] at e
    have q : a+g=a+i := h e
    omega
  have f := PrecioCamino.alta m (BasesPadres.positivo _ _ p) 8
    (fun r _=>by rw [←sumar];exact u _ (by omega))
  unfold PrecioCamino.bruto at f
  linarith only [f]

theorem cerca (p : 0<x) (f : Ajustada x) (e : Primero x C j)
    (n : N<C*x) (m : C*x≤N+x) (l : 16*x≤N) :
    N < iterar j x ∧ iterar j x+1<2*N := by
  have c : 0<C := Nat.pos_of_mul_pos_right (by omega : 0<C*x)
  have g : 2^j*N<2^j*iterar j x := calc
    _ < 2^j*(C*x) := Nat.mul_lt_mul_of_pos_left n (by positivity)
    _ = 2^j*C*x := by rw [mul_assoc]
    _ < 3^peso j x*x := Nat.mul_lt_mul_of_pos_right e.1 p
    _ ≤ _ := BasesPadres.cota _ _
  refine ⟨Nat.lt_of_mul_lt_mul_left g,?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (minimo c e).1.ne'
  have h : 7*iterar i x≤8*(N+x) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^i)
    calc
      _ = 7*2^i*iterar i x := by ring
      _ ≤ _ := f i
      _ ≤ 8*(2^i*C)*x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8
          (e.2 i (by omega)))
      _ = 2^i*(8*(C*x)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m)
  rw [CodexBVisita.paso]
  unfold T
  split <;> omega

theorem salta (a x i j : ℕ) :
    Mayor x (a+i) (a+j) ↔ Mayor (iterar a x) i j := by
  induction a generalizing x with
  | zero => simp [iterar]
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add,CodexBPodaRecord.paso_mayor,ih,iterar]

theorem agrega (h : Primero (iterar a x) C j) (u : 2^a≤C) :
    Record x (a+j) := by
  have c : 0<C := lt_of_lt_of_le (by positivity : 0<2^a) u
  have g := minimo c h
  refine ⟨by have := g.1;omega,?_⟩
  intro i l
  rcases le_total a i with e|e
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le e
    exact (salta a x z j).mpr (g.2 _ (by omega))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [add_assoc]
  have v : Mayor (iterar i x) 0 (d+j) := by
    unfold Mayor
    simp only [peso,pow_zero,one_mul,mul_one]
    rw [pow_add,Cota.sumaPeso,pow_add,←sumar,mul_comm (2^d)]
    exact ((Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide)
        (show d≤ i+d by omega)).trans u)).trans_lt h.1).trans_le
        (Nat.le_mul_of_pos_left _ (by positivity))
  simpa using (salta i x 0 (d+j)).mpr v

end CodexBRecordCercano

#print axioms CodexBRecordCercano.cola
#print axioms CodexBRecordCercano.cerca
#print axioms CodexBRecordCercano.agrega
