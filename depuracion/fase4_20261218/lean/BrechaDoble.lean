import MargenNatural

/- Separar dos precios cualesquiera hasta 448, no sólo un precio y uno. -/
namespace BrechaDoble
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2048

def prueba (i : Nat) : Bool :=
  let v:=4961*i/7863
  decide (2^i*214770<3^(v+1)*214322 ∧ (0<i → 3^v*214770<2^i*214322))

theorem filas : (List.range 449).all prueba = true := by decide +kernel

theorem extremos {i p : Nat} (l : i≤448) :
    (2^i<3^p → 2^i*214770<3^p*214322) ∧
    (3^p<2^i → 3^p*214770<2^i*214322) := by
  have f:=List.all_eq_true.mp filas i (List.mem_range.mpr (by omega))
  simp only [prueba,decide_eq_true_eq] at f
  let v:=4961*i/7863
  change 2^i*214770<3^(v+1)*214322 ∧ (0<i → 3^v*214770<2^i*214322) at f
  constructor
  · intro h
    have c : v+1≤p:=by
      apply Nat.le_of_not_gt
      intro g
      have z:=Nat.pow_le_pow_right (by decide : 0<3) (show p≤v by omega)
      by_cases e : i=0
      · have : v=0:=by unfold v; omega
        have : p=0:=by omega
        simp [this,e] at h
      have :=f.2 (by omega)
      omega
    exact Nat.lt_of_lt_of_le f.1 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) c))
  intro h
  have e : 0<i:=by
    have :=Nat.one_le_pow p 3 (by decide)
    by_cases g : i=0
    · simp [g] at h
    omega
  have c : p≤v:=by
    apply Nat.le_of_not_gt
    intro g
    have :=Nat.pow_le_pow_right (by decide : 0<3) (show v+1≤p by omega)
    omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) c)) (f.2 e)

theorem escala {j d p w : Nat} (m : j≤448) (n : d≤448)
    (f : 2^j*3^p<2^d*3^w) :
    2^j*3^p*214770<2^d*3^w*214322 := by
  have s:=MargenNatural.escalar f
  have u : 2^(j-d)*3^(p-w)*214770<2^(d-j)*3^(w-p)*214322:=by
    by_cases a : p≤w
    · rw [Nat.sub_eq_zero_of_le a,Nat.pow_zero,Nat.mul_one] at s ⊢
      by_cases b : d≤j
      · rw [Nat.sub_eq_zero_of_le b,Nat.pow_zero,Nat.one_mul] at s ⊢
        exact (extremos (by omega)).1 s
      rw [Nat.sub_eq_zero_of_le (show j≤d by omega),Nat.pow_zero] at s ⊢
      omega
    have b : j≤d:=by
      by_cases h : d≤j
      · have q:=Nat.one_le_pow (j-d) 2 (by decide)
        have r:=Nat.one_le_pow (p-w) 3 (by decide)
        rw [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (show w≤p by omega),
          Nat.pow_zero] at s
        have := Nat.mul_le_mul q r
        omega
      omega
    rw [Nat.sub_eq_zero_of_le b,Nat.pow_zero,Nat.one_mul,
      Nat.sub_eq_zero_of_le (show w≤p by omega),Nat.pow_zero,Nat.mul_one] at s ⊢
    exact (extremos (by omega)).2 s
  have e:=Nat.mul_lt_mul_of_pos_left u
    (Nat.mul_pos (Nat.pow_pos (n:=min j d) (by decide : 0<2))
      (Nat.pow_pos (n:=min p w) (by decide : 0<3)))
  rw [←Nat.mul_assoc,MargenNatural.factor,←Nat.mul_assoc,
    Nat.min_comm j d,Nat.min_comm p w,MargenNatural.factor] at e
  exact e

theorem brecha {j d p w x : Nat} (g : 214322≤x) (m : j≤448) (n : d≤448)
    (f : 2^j*3^p<2^d*3^w) : 2^j*3^p*(x+448)<2^d*3^w*x := by
  obtain ⟨q,rfl⟩:=Nat.exists_eq_add_of_le g
  rw [Nat.add_right_comm,Nat.mul_add,Nat.mul_add (2^d*3^w)]
  exact Nat.add_lt_add_of_lt_of_le (escala m n f) (Nat.mul_le_mul_right _ (Nat.le_of_lt f))

#print axioms filas
#print axioms extremos
#print axioms brecha
end BrechaDoble
