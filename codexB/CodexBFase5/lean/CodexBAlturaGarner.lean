import CodexBFilasEnteras

/- Codex B · Las tres definiciones del enunciado de Garner del
   laboratorio. Los dos relojes se traducen sin usar Alpacas ni Gao. -/
namespace CodexBAlturaGarner
open Salidas Reinicios CodexBTrazo CodexBUveReal IgualdadIdentitaria
variable {x d w i : ℕ}

def C (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1
def altura (n h : ℕ) : Prop := C^[h] n = 1 ∧ ∀ k, k < h → C^[k] n ≠ 1
def mitades (n h : ℕ) : ℕ := ((Finset.range h).filter (fun k => C^[k] n % 2 = 0)).card

theorem clasico (n i : ℕ) : C^[i] n=camino i n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih];rfl

theorem paso (n i : ℕ) :
    mitades n (i+1)=mitades n i+if camino i n%2=0 then 1 else 0 := by
  unfold mitades
  rw [Finset.range_add_one,Finset.filter_insert,clasico]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem cuenta (n d : ℕ) : mitades n (d+peso d n)=d := by
  induction d with
  | zero => simp [mitades,peso]
  | succ d ih =>
    rw [CodexBImparesDistintos.peso_uno,
      show d+1+(peso d n+iterar d n%2)=d+peso d n+1+iterar d n%2 by omega]
    by_cases g : iterar d n%2=0
    · rw [g,add_zero,paso,atajo,ite_eq_left g,ih]
    have v : iterar d n%2=1 := by omega
    rw [v,paso,paso,camino_mas_uno,atajo,ite_eq_right g,ih,paso_impar v,
      ite_eq_left (show (3*iterar d n+1)%2=0 by omega)]

theorem ciclo (i : ℕ) : camino i 1=1 ∨ camino i 1=2 ∨ camino i 1=4 := by
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    rw [camino_mas_uno]
    rcases ih with a|a|a <;> rw [a] <;> decide

theorem final (g : Trazo d w x 8) :
    altura x (d+3+w) ∧ mitades x (d+3+w)=d+3 := by
  have a := junta g (by decide : Trazo 3 0 8 1)
  have f : camino (d+w) x=8 := by rw [←g.2,atajo,g.1]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [clasico,←g.2,add_right_comm d 3,camino_suma,atajo,g.1]
    rfl
  · intro k t h
    rw [clasico] at h
    by_cases l : k≤d+w
    · obtain ⟨j,u⟩ := Nat.exists_eq_add_of_le l
      rw [u,camino_suma,h] at f
      have := ciclo j
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge l)
    rw [camino_suma,f] at h
    rcases show j=1 ∨ j=2 by omega with a|a <;> subst j <;> revert h <;> decide
  rw [←show peso (d+3) x=w from a.2,cuenta]

end CodexBAlturaGarner

#print axioms CodexBAlturaGarner.cuenta
#print axioms CodexBAlturaGarner.final

