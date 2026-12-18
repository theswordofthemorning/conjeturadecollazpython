/- Si dos aproximaciones sucesivas son buenas, su error con signo
   sigue exactamente la relación prevista. -/
namespace SeparacionCierre

theorem seguir {x y m n M a b r s t : Int}
    (rx : r=m*x-a*M) (ry : s=n*y-b*M)
    (enlace : 3*y=2*x+t*M)
    (l : -M<3*m*s-2*n*r) (u : 3*m*s-2*n*r<M) :
    3*m*s=2*n*r := by
  have d : M ∣ 3*m*s-2*n*r := by
    refine ⟨m*n*t-3*m*b+2*n*a, ?_⟩
    rw [rx,ry]
    have h := congrArg (fun z => m*n*z) enlace
    grind
  obtain ⟨k,h⟩ := d
  have p : 0 < M := by omega
  rcases Int.lt_trichotomy k 0 with o|o|o
  · have j := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (Int.le_of_lt p)
    rw [Int.mul_neg_one] at j
    omega
  · rw [o,Int.mul_zero] at h
    omega
  · have j := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.le_of_lt p)
    rw [Int.mul_one] at j
    omega

theorem longitud (k C : Nat) (h : C+1 ≤ k) :
    2^(10*k+1+C)<3^(7*k) := by
  have t : 2^(11*k) < 3^(7*k) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) t

theorem margen {M D u v : Nat} (f : D=16*u)
    (g : 0<M) (a : v*D ≤ 10*M) : u*v < M := by
  rw [f,Nat.mul_left_comm,Nat.mul_comm v u] at a
  omega

theorem acumular (a m : Nat → Nat) (j : Nat)
    (pos : ∀ i, 0 < m i)
    (paso : ∀ i < j, 3*m i*a (i+1) = 2*m (i+1)*a i) :
    3^j * (a j*m 0) = 2^j * (a 0*m j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := ih (fun i r => paso i (by omega))
    have b := paso j (by omega)
    apply Nat.eq_of_mul_eq_mul_left (pos j)
    rw [Nat.pow_succ, Nat.pow_succ]
    have u := congrArg (fun z => 3^j*m 0*z) b
    have v := congrArg (fun z => 2*m (j+1)*z) h
    grind

theorem imposible (a m : Nat → Nat) (k C : Nat) (h : C+1 ≤ k)
    (pos : ∀ i, 0 < m i) (arranque : 0 < a 0) (cota : a 0 ≤ 2^(10*k+1))
    (ultimo : m (7*k) ≤ 2^C)
    (paso : ∀ i < 7*k, 3*m i*a (i+1) = 2*m (i+1)*a i) : False := by
  have co : (3^(7*k)).Coprime (2^(7*k)) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have div : 3^(7*k) ∣ 2^(7*k)*(a 0*m (7*k)) :=
    ⟨a (7*k)*m 0,(acumular a m (7*k) pos paso).symm⟩
  have b := Nat.le_of_dvd (Nat.mul_pos arranque (pos (7*k))) (co.dvd_of_dvd_mul_left div)
  have g := Nat.le_trans b (Nat.mul_le_mul cota ultimo)
  rw [← Nat.pow_add] at g
  exact Nat.not_lt_of_ge g (longitud k C h)

theorem separacion (x : Nat → Int) (M k C : Nat) (h : C+1 ≤ k)
    (modulo : M=16*2^C*2^(10*k))
    (arranque : ∀ m : Nat, 0<m → m≤2^C → ∀ b : Int, (m:Int)*x 0 ≠ b*M)
    (enlace : ∀ i < 7*k, ∃ t : Int, 3*x (i+1)=2*x i+t*M) :
    ∃ i ≤ 7*k, ∀ m : Nat, 0<m → m≤2^C → ∀ b : Int,
      2^(10*k+1) < ((m:Int)*x i - b*M).natAbs := by
  classical
  apply Classical.byContradiction
  intro contra
  have aprox : ∀ i : Nat, ∃ p : Nat × Int,
      0<p.1 ∧ p.1 ≤ 2^C ∧ (i ≤ 7*k →
        ((p.1:Int)*x i - p.2*M).natAbs ≤ 2^(10*k+1)) := by
    intro i
    by_cases e : i ≤ 7*k
    · apply Classical.byContradiction
      intro z
      apply contra
      refine ⟨i,e,?_⟩
      intro m g f b
      apply Nat.lt_of_not_ge
      intro q
      exact z ⟨(m,b),g,f,fun _ => q⟩
    · exact ⟨(1,0),by decide,Nat.pow_pos (by decide),fun u => (e u).elim⟩
  let p := fun i => Classical.choose (aprox i)
  let m := fun i => (p i).1
  let b := fun i => (p i).2
  let r := fun i => (m i:Int)*x i - b i*M
  have datos (i : Nat) : 0<m i ∧ m i ≤ 2^C ∧ (i≤7*k → (r i).natAbs ≤ 2^(10*k+1)) :=
    Classical.choose_spec (aprox i)
  have g := arranque (m 0) (datos 0).1 (datos 0).2.1 (b 0)
  have ini : 0 < (r 0).natAbs := by unfold r; omega
  refine imposible (fun i => (r i).natAbs) m k C h (fun i => (datos i).1) ini
    ((datos 0).2.2 (by omega)) (datos _).2.1 ?_
  intro i hi
  have iz := Nat.mul_le_mul (datos i).2.1 ((datos (i+1)).2.2 (by omega))
  have de := Nat.mul_le_mul (datos (i+1)).2.1 ((datos i).2.2 (by omega))
  have cota : 5*(2^C*2^(10*k+1)) < M := by
    rw [modulo,Nat.pow_succ, Nat.mul_comm _ 2,Nat.mul_left_comm (2^C) 2,
      Nat.mul_assoc 16]
    have : 0 < 2^C*2^(10*k) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    omega
  have abs : ∀ a : Nat, ∀ y : Int, ((a:Int)*y).natAbs=a*y.natAbs := by
    intro a y
    simp [Int.natAbs_mul]
  rw [← abs] at iz de
  obtain ⟨t,u⟩ := enlace i hi
  have e := seguir (a:=b i) (b:=b (i+1)) (m:=m i) (n:=m (i+1))
    (r:=r i) (s:=r (i+1)) rfl rfl u
  rw [Int.mul_assoc,Int.mul_assoc] at e
  have z := congrArg Int.natAbs (e (by omega) (by omega))
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at z
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact z

#print axioms separacion
#print axioms acumular
#print axioms imposible

#print axioms seguir
#print axioms longitud
#print axioms margen
end SeparacionCierre
