import ColaPareja

/-!
  Palabras disjuntas de T en una sola rama. Para un origen que recorre
  todos los restos de k bits, conocidos los primeros d, el resto del
  recorrido aún recibe un origen uniforme módulo 2^(k-d).
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

def Local (k : ℕ) (f : ℕ → ℝ) := ∀ n r, f (2^k*n+r)=f r

def mediaB (k : ℕ) (f : ℕ → ℝ) := (∑ r ∈ range (2^k), f r)/(2:ℝ)^k

theorem Local.alarga (hf : Local k f) (h : k≤m) : Local m f := by
  intro n r
  rw [show (2:ℕ)^m*n=2^k*(2^(m-k)*n) by rw [← mul_assoc,←pow_add,Nat.add_sub_of_le h],hf]

theorem Local.gira (hf : Local k f) (hw : Odd w) (c : ℕ) :
    mediaB k (fun x => f (c+w*x)) = mediaB k f := by
  obtain ⟨ha,hb⟩ := Parejas.permuta hw k c
  have e (x : ℕ) : f (x%2^k) = f x := by
    rw [←hf (x/2^k),add_comm,Nat.mod_add_div]
  have hs := sum_image (f:=f) hb
  simp only [ha,e] at hs
  unfold mediaB
  rw [hs]

theorem Local.sube (hf : Local k f) (h : k≤m) : mediaB m f = mediaB k f := by
  let n := 2^(m-k)
  have e : 2^k*n=2^m := by unfold n; rw [←pow_add,Nat.add_sub_of_le h]
  have t : (2:ℝ)^k*n=2^m := by exact_mod_cast e
  unfold mediaB
  rw [←e,acumular f _ _ hf,←t]
  have hn : 0<(n:ℝ) := by unfold n; positivity
  field_simp

theorem tirada (d k x : ℕ) : iterar (d+k) x = iterar k (iterar d x) := by
  induction d generalizing x with
  | zero => simp [iterar]
  | succ d ih => rw [Nat.succ_add,iterar,iterar,ih]

theorem sesgo (d x : ℕ) : ∃ z C, Odd C ∧
    ∀ i, iterar d (x%2^d+2^d*i)=z+C*i := by
  let p := walk d (x%2^d) (0,0)
  refine ⟨p.2,3^p.1,Odd.pow (by decide : Odd 3),fun i => ?_⟩
  have h := (Parejas.leer i (Nat.mod_lt x (by positivity : 0<2^d)) (0,0)).1
  simpa only [lift,p,pow_zero,one_mul,zero_add] using h

theorem Local.lee (hf : Local k f) (j : ℕ) :
    Local (j+k) (fun x => f (iterar j x)) := by
  intro n r
  obtain ⟨z,C,_,he⟩ := sesgo j r
  have hr : 2^(j+k)*n+r = r%2^j+2^j*(2^k*n+r/2^j) := by
    rw [mul_add,add_left_comm,Nat.mod_add_div,pow_add,mul_assoc]
  simp only [hr,he]
  rw [show z+C*(2^k*n+r/2^j)=2^k*(C*n)+(z+C*(r/2^j)) by ring,hf,←he,
    Nat.mod_add_div]

theorem suma_rectangular (b a : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range (b*a), f n) = ∑ r ∈ range b, ∑ i ∈ range a, f (r+b*i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ,sum_add_distrib,add_comm (b*a)]

theorem factor (hf : Local d f) (hg : Local k g) :
    mediaB (d+k) (fun x => f x*g (iterar d x)) = mediaB d f * mediaB k g := by
  have h (r : ℕ) (hr : r ∈ range (2^d)) :
      (∑ i ∈ range (2^k), f (r+2^d*i)*g (iterar d (r+2^d*i))) =
      f r * ∑ i ∈ range (2^k), g i := by
    obtain ⟨z,C,hc,e⟩ := sesgo d r
    rw [Nat.mod_eq_of_lt (mem_range.mp hr)] at e
    simp only [e,show ∀ i, f (r+2^d*i)=f r by intro i; rw [add_comm,hf],← mul_sum]
    exact congrArg (f r * ·) (div_left_inj' (by positivity : (2:ℝ)^k ≠ 0) |>.mp (hg.gira hc z))
  unfold mediaB
  rw [pow_add,pow_add,suma_rectangular,sum_congr rfl h,←sum_mul,div_mul_div_comm]

theorem desplaza (hf : Local k f) (j : ℕ) :
    mediaB (j+k) (fun x => f (iterar j x)) = mediaB k f := by
  have h := factor (show Local j (fun _ => 1) by intros n r; rfl) hf
  simpa [mediaB] using h

#print axioms Local.alarga
#print axioms Local.gira
#print axioms Local.sube
#print axioms tirada
#print axioms sesgo
#print axioms Local.lee
#print axioms suma_rectangular
#print axioms factor
#print axioms desplaza
end
end Baile
