/- Cota al término de una palabra y eliminación de los mínimos pequeños. -/
import PalabrasExcursion
namespace RetornoExcursion
open Salidas PalabrasExcursion
variable {l w x k b : Nat} {p : Nat → Prop}

theorem final (l x : Nat) :
    2^l*iterar l x < 3^(cuenta l x)*(x+2^l) := by
  induction l generalizing x with
  | zero => simp [cuenta,iterar]
  | succ l ih =>
    have e := Nat.mul_lt_mul_left (by decide : 0<2) |>.mpr (ih (T x))
    rw [← Nat.mul_assoc,Nat.mul_left_comm 2 (3^_)] at e
    rw [Nat.pow_succ',show iterar (l+1) x=iterar l (T x) by
      rw [Nat.add_comm l 1,sumar]; rfl,cuenta,Nat.pow_add,Nat.mul_assoc (3^_)]
    refine Nat.lt_of_lt_of_le e (Nat.mul_le_mul_left _ ?_)
    by_cases u : x%2=0
    · rw [u,Nat.pow_zero,Nat.one_mul]
      unfold T; split <;> omega
    rw [show x%2=1 by omega,Nat.pow_one]
    have := Nat.pow_pos (n:=l) (by decide : 0<2)
    unfold T; split <;> omega

theorem cota (u : x<18*3^b*2^l) (e : cuenta l x=w) :
    iterar l x<19*3^(b+w) := by
  have r := final l x
  rw [e] at r
  have d := Nat.pow_pos (n:=b) (by decide : 0<3)
  have h : x+2^l≤19*3^b*2^l := by
    have a := Nat.mul_le_mul_right (2^l) d
    rw [Nat.mul_assoc] at u ⊢
    omega
  have v := Nat.lt_of_lt_of_le r (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_comm (3^w),Nat.mul_comm (19*3^b),Nat.mul_assoc, Nat.mul_assoc 19,← Nat.pow_add] at v
  exact Nat.lt_of_mul_lt_mul_left v

theorem borrar (u : Muchos (k+1) p) (b : Nat) :
    Muchos k (fun x => p x ∧ x≠b) := by
  obtain ⟨f,d,h⟩ := u
  let g (i : Nat) := if f i=b then k else i
  have a (i : Nat) (q : i<k) : g i<k+1 := by unfold g; split <;> omega
  refine ⟨fun i => f (g i),?_,?_⟩
  · intro i q
    refine ⟨d _ (a i q),?_⟩
    dsimp only
    unfold g
    split
    · rename_i e
      intro w
      have := h _ _ (by omega) (by omega) (e.trans w.symm)
      omega
    assumption
  intro i j c v e
  have z := h _ _ (a i c) (a j v) e
  unfold g at z
  split at z <;> split at z
  · rename_i y w
    exact h _ _ (by omega) (by omega) (y.trans w.symm)
  all_goals omega

theorem quitar (u : Muchos (k+b) p) :
    Muchos k (fun x => p x ∧ b≤x) := by
  induction b generalizing k with
  | zero => exact imagen (f:=id) u (fun _ h => ⟨h,Nat.zero_le _⟩) (fun _ _ _ _ h => h)
  | succ b ih =>
    rw [show k+(b+1)=k+1+b by omega] at u
    have a := borrar (ih u) b
    refine imagen (f:=id) a ?_ (fun _ _ _ _ h => h)
    rintro x ⟨⟨h,v⟩,q⟩
    exact ⟨h,by change b+1≤x; omega⟩

theorem recortar (h : Muchos l p) (a : k≤l) : Muchos k p := by
  obtain ⟨f,v,u⟩ := h
  exact ⟨f,fun i g => v i (by omega),fun i j g b => u i j (by omega) (by omega)⟩

end RetornoExcursion
#print axioms RetornoExcursion.final
#print axioms RetornoExcursion.cota
#print axioms RetornoExcursion.quitar
