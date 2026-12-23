import CodexBPasoCualquiera

/- Codex B · Para una progresión entera de paso positivo arbitrario
   hay una fórmula común que minimiza todas las filas positivas.
   También la fila cero cuando el inicio alcanza el primer bloque. -/
namespace CodexBFormulaUniversal
open Salidas Reinicios CodexBPasoCualquiera CodexBDistanciaPotencias
open CodexBMenorPaso CodexBReduccionClasica
attribute [local irreducible] T iterar peso
variable {x a y B z w k d u b n m A : ℕ}

def Socio (x a y B : ℕ) := 0<B ∧ Clasica y B x a
def Gana (x a m A n : ℕ) := ∀ y B, Socio x a y B →
  m+A*n<y+B*n ∨ (m=y ∧ A=B)

def Conjunto (x a : ℕ) :=
  ∃ m A, Socio x a m A ∧ (∀ y B, Socio x a y B → A≤B) ∧
    ∀ n, 0<n ∨ a≤x → Gana x a m A n

theorem inicio (l : 2^d*3^u≤x) : 3^(peso d x+u) ≤ iterar d x := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^d)
  rw [pow_add,mul_left_comm _ (3^peso d x)]
  exact (Nat.mul_le_mul_left _ l).trans (BasesPadres.cota d x)

theorem gana (s : Separa (peso d x+u)) (h : Odd k) (r : ¬3∣k)
    (g : Elegida (iterar d x) (peso d x+u) m A)
    (p : 0<n ∨ 2^d*3^u≤x) : Gana x (2^d*(3^u*k)) m (A*k) n := by
  intro y B v
  obtain ⟨C,t,rfl⟩ := (lista h r).mp v
  have a : m+A*(k*n)<y+C*(k*n) ∨ (m=y ∧ A=C) := by
    by_cases b : n=0
    · have l := inicio (p.resolve_left (by omega))
      simpa only [b,mul_zero,add_zero] using CodexBElegidaPorFila.minimo s l g t
    have e := Nat.odd_iff.mp h
    exact CodexBElegidaPorFila.punto s g t (Nat.mul_pos (by omega) (by omega))
  rw [mul_assoc,mul_assoc C]
  exact a.imp_right (fun ⟨u,v⟩=>⟨u,congrArg (·*k) v⟩)

theorem formula (s : Separa (peso d x+u)) (h : Odd k) (r : ¬3∣k) :
    Conjunto x (2^d*(3^u*k)) := by
  obtain ⟨m,A,g⟩ := existe (iterar d x) (peso d x+u)
  refine ⟨m,A*k,(lista h r).mpr ⟨A,g.1,rfl⟩,?_,?_⟩
  · intro y B v
    obtain ⟨C,t,rfl⟩ := (lista h r).mp v
    exact Nat.mul_le_mul_right _ (g.2.1 _ _ t)
  intro n p
  refine gana s h r g (p.imp_right fun l=>?_ )
  have e := Nat.odd_iff.mp h
  rw [←mul_assoc] at l
  exact (Nat.le_mul_of_pos_right _ (show 0<k by omega)).trans l

theorem hasta (h : Odd k) (r : ¬3∣k) (p : peso d x+u≤4096) :
    Conjunto x (2^d*(3^u*k)) := formula (verificada p) h r

theorem general (s : CotaExterna) (x a : ℕ) (p : 0<a) : Conjunto x a := by
  obtain ⟨d,u,k,rfl,h,r⟩ := descompone p
  exact formula (CodexBDistanciaPotencias.general s _) h r

theorem unica (g : Socio x a m A) (h : Socio x a y B)
    (p : Gana x a m A n) (q : Gana x a y B n) : m=y ∧ A=B :=
  (p y B h).resolve_left (fun l=>(q m A g).elim (fun s=>l.not_ge s.le)
    (fun ⟨e,v⟩=>l.ne (by rw [e,v])))

end CodexBFormulaUniversal
#print axioms CodexBFormulaUniversal.inicio
#print axioms CodexBFormulaUniversal.gana
#print axioms CodexBFormulaUniversal.formula
#print axioms CodexBFormulaUniversal.hasta
#print axioms CodexBFormulaUniversal.general
#print axioms CodexBFormulaUniversal.unica
