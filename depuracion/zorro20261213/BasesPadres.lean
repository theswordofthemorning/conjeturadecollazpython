/- Bases de los padres pendientes. El núcleo verifica el descenso finito.
   Un mismo prefijo de paridad extiende cada descenso a una rama infinita.
   Para reproducir: lean -s 131072 BasesPadres.lean, con los módulos previos. -/
import QuinceMenos
namespace BasesPadres
open Salidas QuinceMenos IgualdadIdentitaria

def baja : Nat → Nat → Nat → Bool
  | 0, n, y => y < n
  | h+1, n, y => if y < n then true else baja h n (T y)

theorem correcto (h r x : Nat) (a : baja h r x = true) :
    ∃ i, i ≤ h ∧ iterar i x < r := by
  induction h generalizing x with
  | zero =>
    simp [baja] at a
    exact ⟨0, Nat.le_refl _, a⟩
  | succ h ih =>
    rw [baja] at a
    split at a
    · exact ⟨0, Nat.zero_le _, by rw [iterar]; assumption⟩
    · obtain ⟨i,e,hi⟩ := ih (T x) a
      exact ⟨i+1, by omega, hi⟩

theorem positivo (i r : Nat) (h : 0 < r) : 0 < iterar i r := by
  induction i generalizing r with
  | zero => exact h
  | succ i ih =>
    rw [iterar]
    apply ih
    unfold T
    split <;> omega

theorem cota (i r : Nat) :
    3^Reinicios.peso i r * r ≤ 2^i * iterar i r := by
  induction i generalizing r with
  | zero => simp [iterar, Reinicios.peso]
  | succ i ih =>
    have u : 3^(r%2)*r ≤ 2*T r := by
      unfold T
      rcases Nat.mod_two_eq_zero_or_one r with e|e <;> rw [e] <;> simp <;> omega
    rw [iterar, Reinicios.peso, Nat.pow_add, Nat.pow_succ']
    calc
      _ = 3^Reinicios.peso i (T r) * (3^(r%2)*r) := by
        rw [Nat.mul_comm (3^(r%2)),Nat.mul_assoc]
      _ ≤ 3^Reinicios.peso i (T r) * (2*T r) := Nat.mul_le_mul_left _ u
      _ = 2 * (3^Reinicios.peso i (T r)*T r) := by rw [Nat.mul_left_comm]
      _ ≤ 2 * (2^i*iterar i (T r)) := Nat.mul_le_mul_left 2 (ih _)
      _ = _ := (Nat.mul_assoc _ _ _).symm

theorem prolongar {i r : Nat} (d : iterar i r < r) (b : Nat) :
    0 < iterar i (r+2^i*b) ∧ iterar i (r+2^i*b) < r+2^i*b := by
  refine ⟨positivo _ _ (by omega),?_⟩
  have l : 3^Reinicios.peso i r < 2^i :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (cota i r)
      (Nat.mul_lt_mul_of_pos_left d (by exact Nat.pow_pos (by decide))))
  rw [(Reinicios.alzar i r b).1]
  exact Nat.add_lt_add_of_lt_of_le d (Nat.mul_le_mul_right _ (Nat.le_of_lt l))

theorem ejemplo (u : Nat) :
    iterar 20 (212383+9437184*u) = 107641+4782969*u ∧
    iterar 20 (212383+9437184*u) < 212383+9437184*u := by
  have e := afin (k:=20) (r:=212383) (s:=12) (x:=107641) (by decide +kernel) 9 u
  change iterar 20 (212383+9437184*u) = 107641+4782969*u at e
  exact ⟨e,by omega⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem finito : pendientes.all (fun r => decide (2 ≤ r ∧ r < MF) && baja 167 r r)
    = true := by decide +kernel

theorem rama {r : Nat} (a : r ∈ pendientes) :
    ∃ i, i ≤ 167 ∧ iterar i r < r ∧ ∀ t, 2^i ∣ MF*t →
      0 < iterar i (r+MF*t) ∧ iterar i (r+MF*t) < r+MF*t := by
  have e := List.all_eq_true.mp finito r a
  obtain ⟨i,hi,d⟩ := correcto 167 r r (Bool.and_eq_true_iff.mp e).2
  refine ⟨i,hi,d,?_⟩
  intro t ht
  obtain ⟨b,hb⟩ := ht
  rw [hb]
  exact prolongar d b

theorem intervalo (n : Nat) (p : 1 ≤ n) (l : n < MF) : LlegaA1 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases u : n=1
    · subst n
      exact ⟨0,rfl⟩
    have men : ∃ m, 1 ≤ m ∧ m<n ∧ Identicos n m := by
      by_cases a : n % MF ∈ pendientes
      · rw [Nat.mod_eq_of_lt l] at a
        obtain ⟨i,_,d,_⟩ := rama a
        exact ⟨iterar i n,positivo _ _ p,d,adelante i n⟩
      · exact salvo_pendientes n (by omega) a
    obtain ⟨m,pm,mn,e⟩ := men
    exact (mismo_destino e).mpr (ih m mn pm (by omega))

theorem bases {r : Nat} (a : r ∈ pendientes) : LlegaA1 r := by
  have e := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp finito r a)).1
  exact intervalo r (by omega) e.2

#print axioms finito
#print axioms ejemplo
#print axioms rama
#print axioms intervalo
#print axioms bases
end BasesPadres
