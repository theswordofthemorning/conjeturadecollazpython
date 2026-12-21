import TestMatriz

/- Los gastos se aumentan, por fila, a millonésimas enteras.
   Se usa un predicado decidible para los cálculos del núcleo. -/
namespace TablaCritica
open TestMatriz
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

def datos : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,0,0)
  | 1 => (26,1923,7731)
  | 2 => (26,3846,15462)
  | 3 => (39,5128,20616)
  | 4 => (78,5769,23193)
  | 5 => (78,6410,25770)
  | 6 => (78,7051,28347)
  | 7 => (78,7692,30924)
  | 8 => (71,8396,33755)
  | 9 => (116,8827,35488)
  | 10 => (114,9144,37252)
  | 11 => (92,9431,39437)
  | 12 => (73,9696,42191)
  | 13 => (58,9940,45657)
  | 14 => (47,10161,49934)
  | 15 => (39,10358,55088)
  | 16 => (31,10542,61572)
  | 17 => (27,10700,69017)
  | 18 => (21,10852,78589)
  | 19 => (18,10985,89756)
  | _ => (0,0,0)

def cc (i : ℕ) := (datos i).2.1
def tt (i : ℕ) := (datos i).1
def rr (i : ℕ) := (datos i).2.2

def C (i : ℕ) : ℝ := (cc i:ℝ)/10000
def Tasa (i : ℕ) : ℝ := (tt i:ℝ)/100
def R (i : ℕ) : ℝ := (rr i:ℝ)/1000000
def d : ℝ := 201/100000

def control (i : ℕ) : Prop :=
  comprueba (cc i) (cc (i+1)) (tt (i+1)) ∧ cc (i+1) ≤ cc i + 10000 ∧
  rr i * tt (i+1) + 201000 ≤ rr (i+1) * tt (i+1) ∧
  (i < 16 → 2010 ≤ rr (i+1) ∧ 100*cc (i+1)+2010 ≤ 1000000+rr (i+1))

instance (i : ℕ) : Decidable (control i) := by unfold control; infer_instance

theorem finito : ∀ i : Fin 19, control i.val := by decide +kernel

theorem paso {i : ℕ} (h : i<19) :
    Fila (C i) (C (i+1)) (Tasa (i+1)) ∧
    C (i+1)-C i ≤ 1 ∧ R i + d / Tasa (i+1) ≤ R (i+1) ∧
    (i<16 → d ≤ R (i+1) ∧ C (i+1)-1+d ≤ R (i+1)) := by
  obtain ⟨v,u,g,w⟩ := finito ⟨i,h⟩
  have b : Fila (C i) (C (i+1)) (Tasa (i+1)) := valida v
  refine ⟨b,?_,?_,?_⟩
  · have l : (cc (i+1):ℝ) ≤ cc i + 10000 := by exact_mod_cast u
    unfold C
    linarith only [l]
  · have z : (rr i:ℝ) * tt (i+1) + 201000 ≤ rr (i+1)* (tt (i+1):ℝ) := by exact_mod_cast g
    rw [←le_sub_iff_add_le',div_le_iff₀ b.tiempo]
    unfold R Tasa d
    linarith only [z]
  · intro e
    obtain ⟨f,l⟩ := w e
    have a : 2010 ≤ (rr (i+1):ℝ) := by exact_mod_cast f
    have k : 100 * (cc (i+1):ℝ) + 2010 ≤ 1000000 + rr (i+1) := by exact_mod_cast l
    unfold d R C
    constructor <;> linarith only [a,k]

theorem auxiliar : Fila 1 (1026/1000) (33/100) := by
  have v := valida (show comprueba 10000 10260 33 by decide +kernel)
  norm_num at v ⊢
  exact v

theorem saldo : C 19 - 1 - R 19 > 87/10000 := by
  norm_num [C,cc,R,rr,datos]

theorem inicio : C 0 = 0 ∧ R 0 = 0 := by norm_num [C,cc,R,rr,datos]
theorem positivo (i : ℕ) : 0 ≤ C i := by unfold C; positivity
theorem pagado (i : ℕ) : 0 ≤ R i := by unfold R; positivity

end
end TablaCritica

#print axioms TablaCritica.finito
#print axioms TablaCritica.paso
#print axioms TablaCritica.auxiliar
#print axioms TablaCritica.saldo
