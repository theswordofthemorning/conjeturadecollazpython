/- Peso de las palabras con exactamente w impares.
   El máximo de 3^(l-w)·C(l,w) en l múltiplo de cuatro. -/
namespace BinomioExcursion

def elegir : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | l+1,w+1 => elegir l w + elegir l (w+1)

variable {l w : Nat}

theorem cero (l : Nat) : elegir l 0=1 := by cases l <;> rfl

theorem fuera (b : l<w) : elegir l w=0 := by
  induction l generalizing w with
  | zero => cases w with
    | zero => omega
    | succ => rfl
  | succ l ih =>
    cases w with
    | zero => omega
    | succ w => rw [elegir,ih (by omega),ih (by omega)]

theorem relacion (l w : Nat) :
    (w+1)*elegir l (w+1)+w*elegir l w=l*elegir l w := by
  induction l generalizing w with
  | zero => cases w <;> simp [elegir]
  | succ l ih =>
    cases w with
    | zero =>
      have := ih 0
      rw [cero] at this
      rw [cero,elegir,cero]
      omega
    | succ w =>
      have a := ih w
      have b := ih (w+1)
      simp only [elegir]
      simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at a b ⊢
      omega

def masa (l w : Nat) := elegir l w * 3^(l-w)

theorem lado (h : w<l) :
    (3*(w+1))*masa l (w+1)+w*masa l w=l*masa l w := by
  have y := congrArg (· * 3^(l-w)) (relacion l w)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc w,Nat.mul_assoc l] at y
  unfold masa
  rw [← y]
  congr 1
  rw [show l-w=l-(w+1)+1 by omega,Nat.pow_succ',Nat.mul_left_comm (elegir l (w+1)) 3,
      Nat.mul_assoc,Nat.mul_left_comm 3 (w+1)]

theorem sube (g : l=4*k) (b : w<k) : masa l w≤masa l (w+1) := by
  have r := lado (by omega : w<l)
  have d := Nat.mul_le_mul_right (masa l w) (by omega : 3*(w+1)+w≤l)
  rw [Nat.add_mul] at d
  exact Nat.le_of_mul_le_mul_left (by omega : (3*(w+1))*masa l w≤(3*(w+1))*masa l (w+1)) (by omega)

theorem baja (g : l=4*k) (a : k≤w) (b : w<l) : masa l (w+1)≤masa l w := by
  have r := lado b
  have d := Nat.mul_le_mul_right (masa l w) (by omega : l≤3*(w+1)+w)
  rw [Nat.add_mul] at d
  exact Nat.le_of_mul_le_mul_left (by omega : (3*(w+1))*masa l (w+1)≤(3*(w+1))*masa l w) (by omega)

theorem maximo (g : l=4*k) (b : w≤l) : masa l w≤masa l k := by
  rcases Nat.le_total w k with e|e
  · obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le e
    have y (n : Nat) (q : w+n≤k) : masa l w≤masa l (w+n) := by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih => exact Nat.le_trans (ih (by omega)) (sube g (by omega))
    rw [h]
    exact y _ (by omega)
  obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le e
  subst w
  clear e
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (baja (w:=k+d) g (by omega) (by omega)) (ih (by omega))

end BinomioExcursion
#print axioms BinomioExcursion.relacion
#print axioms BinomioExcursion.maximo
