/- Localización de la moda y traslado al coeficiente solicitado. -/
import MasaBinomial
namespace ModaBinomial
open MasaBinomial BinomioExcursion
variable {n w i m a b : Nat}

theorem vecino (g : i<n) :
    (i+1)*b*termino a b n (i+1)+i*a*termino a b n i=n*a*termino a b n i := by
  have u := congrArg (fun z => z*a^(i+1)*b^(n-i)) (relacion n i)
  change (_+_)*_*_= _ at u
  rw [Nat.add_mul,Nat.add_mul,Nat.pow_succ',show n-i=n-(i+1)+1 by omega,Nat.pow_succ' (n:=n-(i+1))] at u
  unfold termino
  rw [Nat.pow_succ',show n-i=n-(i+1)+1 by omega,Nat.pow_succ' (n:=n-(i+1))]
  grind

theorem sube (d : 0<b) (g : i<n) (s : (i+1)*(a+b)≤(n+1)*a) :
    termino a b n i≤termino a b n (i+1) := by
  have t := vecino (a:=a) (b:=b) g
  have r := Nat.mul_le_mul_right (termino a b n i) s
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos i) d)
  grind

theorem baja (d : 0<b) (g : i<n) (s : (n+1)*a≤(i+1)*(a+b)) :
    termino a b n (i+1)≤termino a b n i := by
  have t := vecino (a:=a) (b:=b) g
  have r := Nat.mul_le_mul_right (termino a b n i) s
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos i) d)
  grind

theorem cima (d : 0<b) (p : m≤n) (q : m*(a+b)≤(n+1)*a)
    (r : (n+1)*a≤(m+1)*(a+b)) (i : Nat) (t : i≤n) :
    termino a b n i≤termino a b n m := by
  rcases Nat.le_total i m with u|u
  · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le u
    have h (l : Nat) (b' : i+l≤m) : termino a b n i≤termino a b n (i+l) := by
      induction l with
      | zero => exact Nat.le_refl _
      | succ l ih =>
        exact Nat.le_trans (ih (by omega)) (sube d (by omega)
          (Nat.le_trans (Nat.mul_le_mul_right _ b') q))
    exact e.symm ▸ h j (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  clear u
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    exact Nat.le_trans (baja (i:=m+j) d (by omega) (Nat.le_trans r
      (Nat.mul_le_mul_right _ (by omega)))) (ih (by omega))

theorem binomio (v : n≤2*w) (s : w≤m) (g : m≤n) : elegir n m≤elegir n w := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le s
  clear s
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have t := baja (a:=1) (b:=1) (by decide) (by omega : w+j<n) (by omega)
    simp only [termino,Nat.one_pow,Nat.mul_one] at t
    exact Nat.le_trans t (ih (by omega))

theorem posicion (a n : Nat) (b : Nat) (g : 0<b) :
    ∃ m, m≤n ∧ m*(a+b)≤(n+1)*a ∧ (n+1)*a≤(m+1)*(a+b) := by
  let m := (n+1)*a/(a+b)
  have e : m*(a+b)≤(n+1)*a := Nat.div_mul_le_self _ _
  have d := Nat.mod_add_div ((n+1)*a) (a+b)
  have h := Nat.mod_lt ((n+1)*a) (by omega : 0<a+b)
  rw [Nat.mul_comm (a+b)] at d
  have z : (n+1)*a<(n+1)*(a+b) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos n)
  refine ⟨m,Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt e z)),e,?_⟩
  rw [Nat.succ_mul m]
  unfold m; omega

end ModaBinomial
#print axioms ModaBinomial.vecino
#print axioms ModaBinomial.cima
#print axioms ModaBinomial.binomio
#print axioms ModaBinomial.posicion
