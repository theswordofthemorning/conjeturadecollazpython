import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Codex B · Elegir la relación de tamaños antes de fijar la V.
   Argumento de casillas multiplicativas, sin logaritmos. -/
namespace CodexBCocientesDensos
variable {g h p q l u : ℝ}
set_option maxHeartbeats 1300000

theorem hueco (g1 : 1<g) (h1 : 1<h) (p1 : 1<p) :
    ∃ a b : ℕ, 0<a ∧ g^a<p*h^b ∧ h^b<p*g^a := by
  classical
  have g0 : 0<g := by linarith
  have h0 : 0<h := by linarith
  have p0 : 0<p := by linarith
  choose f d z using fun i : ℕ => exists_nat_pow_near (one_le_pow₀ g1.le (n:=i)) h1
  let c (i : ℕ) := g^i/h^(f i)
  have A (i : ℕ) : 1≤c i := (one_le_div (by positivity : 0<h^(f i))).mpr (d i)
  have B (i : ℕ) : c i<h := (div_lt_iff₀ (by positivity : 0<h^(f i))).mpr
    (by rw [←pow_succ'];exact z i)
  choose b d1 z1 using fun i=>exists_nat_pow_near (A i) p1
  obtain ⟨K,_,t⟩ := exists_nat_pow_near h1.le p1
  have w (i : ℕ) : b i<K+1 := (pow_lt_pow_iff_right₀ p1).mp
    ((d1 i).trans_lt ((B i).trans t))
  let clase (i : ℕ) : Fin (K+1) := ⟨b i,w i⟩
  obtain ⟨i,j,e,r⟩ : ∃ i j, i<j ∧ b i=b j := by
    obtain ⟨i,j,n,v⟩ := Finite.exists_ne_map_eq_of_infinite clase
    have h' : b i=b j := congrArg Fin.val v
    rcases lt_or_gt_of_ne n with a|a
    · exact ⟨i,j,a,h'⟩
    exact ⟨j,i,a,h'.symm⟩
  have m : f i≤f j := by
    have v := (d i).trans_lt ((pow_lt_pow_right₀ g1 e).trans (z j))
    exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ h1).mp v)
  have R (k v : ℕ) (t' : b k=b v) : c k<p*c v :=
    lt_of_lt_of_le (z1 k) (by rw [t',pow_succ'];exact mul_le_mul_of_nonneg_left (d1 v) p0.le)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le e.le
  obtain ⟨b',o⟩ := Nat.exists_eq_add_of_le m
  have H := R (i+a) i r.symm
  have D := R i (i+a) r
  unfold c at H D
  rw [o,pow_add,pow_add] at H D
  refine ⟨a,b',by omega,?_,?_⟩
  · field_simp at H
    rw [mul_comm p];exact H
  · field_simp at D
    exact D

theorem sube (_g0 : 0<g) (h1 : 1<h) (d : 0<l) {a b : ℕ}
    (v : h^b<g^a) (w : l*g^a<u*h^b) :
    ∃ i j : ℕ, l<g^i/h^j ∧ g^i/h^j<u := by
  have h0 : 0<h := by linarith
  let z := g^a/h^b
  have e : 1<z := (one_lt_div (by positivity : 0<h^b)).mpr v
  have m : l*z<u := by
    rw [show l*z=l*g^a/h^b by unfold z;ring]
    exact (div_lt_iff₀ (by positivity)).mpr w
  obtain ⟨k,t⟩ := exists_pow_lt_of_lt_one d (inv_lt_one_of_one_lt₀ h1)
  rw [inv_pow,inv_lt_iff_one_lt_mul₀ (by positivity)] at t
  obtain ⟨n,f,o⟩ := exists_nat_pow_near t.le e
  refine ⟨a*(n+1),k+b*(n+1),?_⟩
  rw [pow_mul,pow_add h k,pow_mul h b,show (g^a)^(n+1)/(h^k*(h^b)^(n+1))=z^(n+1)/h^k by
    unfold z;rw [div_pow];ring]
  refine ⟨(lt_div_iff₀ (by positivity)).mpr o,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [pow_succ]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right f (by linarith : 0≤z))
  rw [mul_right_comm]
  exact mul_lt_mul_of_pos_right m (by positivity)

theorem denso (g1 : 1<g) (h1 : 1<h)
    (apartados : ∀ a b : ℕ, 0<a → g^a≠h^b) (d : 0<l) (f : l<u) :
    ∃ i j : ℕ, l<g^i/h^j ∧ g^i/h^j<u := by
  have g0 : 0<g := by linarith
  have h0 : 0<h := by linarith
  have u0 := d.trans f
  obtain ⟨a,b,p,x,y⟩ := hueco g1 h1 ((one_lt_div d).mpr f)
  rcases lt_or_gt_of_ne (apartados a b p) with t|t
  · have v : u⁻¹*h^b<l⁻¹*g^a := by
      field_simp at y ⊢
      linarith
    obtain ⟨i,j,r,s⟩ := sube h0 g1 (inv_pos.mpr u0) t v
    refine ⟨j,i,?_,?_⟩
    · rw [←inv_lt_inv₀ (by positivity : 0<g^j/h^i) d,inv_div]
      exact s
    rw [←inv_lt_inv₀ u0 (by positivity : 0<g^j/h^i),inv_div]
    exact r
  apply sube g0 h1 d t
  field_simp at x
  linarith

end CodexBCocientesDensos
#print axioms CodexBCocientesDensos.hueco
#print axioms CodexBCocientesDensos.denso
