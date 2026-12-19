import RutasNumerosas
import Level.Descent.Landings.Landing
import Level.Count.Tree.Range

/-!
  Al menos uno de los dos predecesores impares u y 64u+21 queda
  fuera de cualquier ciclo. Ambos siguen siendo unidades módulo tres.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 30000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzPosDens Gate Passage Ceiling Five
variable {t N B z U M : ℕ} {S : Finset ℕ}

theorem impar_parte (hx : 0<x) : Odd (oddPart x) ∧ oddPart x≤x := by
  obtain ⟨i,y,hy,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  have he : oddPart (2^i*y) = y := by
    induction i with
    | zero => rw [pow_zero,one_mul,oddPart_of_odd hy]
    | succ i ih =>
      have h := hy.pos
      rw [pow_succ',mul_assoc,oddPart_two_mul (by positivity)]
      exact ih (by positivity)
  rw [he]
  exact ⟨hy,Nat.le_mul_of_pos_left _ (by positivity)⟩

theorem aislado (hx : ¬TPeriodic x) (he : tmap^[e] y=x) : ¬TPeriodic y := by
  rintro ⟨n,hn,h⟩
  have ha : Function.IsPeriodicPt tmap n y := h
  have hb := ha.apply_iterate e
  rw [he] at hb
  exact hx ⟨n,hn,hb⟩

theorem sin_retorno (hx : ¬TPeriodic x) (hh : tmap^[i] z=x) (hr : tmap^[j] z=x) :
    i=j := by
  have aux (d k : ℕ) (he : tmap^[d] z=x) (ht : tmap^[k] z=x) : k≤d := by
    apply le_of_not_gt
    intro h
    apply hx
    refine ⟨k-d,by omega,?_⟩
    conv_lhs => rw [←he]
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel h.le,ht]
  exact le_antisymm (aux j i hr hh) (aux i j hh hr)

theorem alterna (ho : Odd u) (h : TPeriodic u) : ¬ TPeriodic (64*u+21) := by
  obtain ⟨i,hi,he⟩ := h
  have hu : Function.IsPeriodicPt tmap i u := he
  have hh : tmap (3*u+1) = tmap u := by
    have ha := Nat.odd_iff.mp ho
    unfold tmap
    rw [ite_eq_left (by omega : (3*u+1)%2=0),ite_eq_right (by omega : ¬u%2=0)]
  have hs : ¬TPeriodic (3*u+1) := by
    rintro ⟨j,hj,hv⟩
    have ht : Function.IsPeriodicPt tmap j (3*u+1) := hv
    have := ht.eq_of_apply_eq hu hj hi hh
    omega
  apply aislado (e:=5+1) hs
  have hz : tmap (64*u+21) = 2^5*(3*u+1) :=
    tmap_of_step (b:=true) (by simp) (by norm_num; omega)
  rw [Function.iterate_succ_apply,hz,tmap_iterate_two_pow_mul]

theorem sustituta (hb : Odd b) (ho : Odd u) (ht : Trace b u 1 e) :
    ∃ d, Trace b (64*u+21) 1 d := by
  have he : collatzAccel u=b := ht.accel hb ho
  have hu := two_pow_mul_collatzAccel u
  rw [he] at hu
  refine ⟨_,(Trace.refl hb.pos).letter (by omega : 1≤6+padicValNat 2 (3*u+1))
    (Nat.odd_iff.mpr (by omega : (64*u+21)%2=1)) ?_⟩
  rw [pow_add,Nat.mul_assoc,hu]
  norm_num
  omega

#print axioms impar_parte
#print axioms sin_retorno
#print axioms alterna
#print axioms sustituta
end
end Ratón.Tronco
