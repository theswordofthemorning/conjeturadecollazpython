import ProgresionAlta

/-! Citas clásicas en las mismas dos fechas para toda la progresión,
  incluso cuando el punto de reunión es un par intermedio. -/
namespace Escalas
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power RelojesLibres Auditoria Ritmo
open scoped Classical
noncomputable section
variable {a b c d u x y h k H i j : ℕ} {S : Finset ℕ}
variable {v m r s t : ℕ}
open CollatzPosDens.Level.FixedTime

theorem penultimo (he : clock x i=s+1) : collatz^[s] x=2*advance x i := by
  cases i with
  | zero => simp [clock,oddCount] at he
  | succ i =>
    rw [clock_step] at he
    have h : s=advance x i%2+clock x i := by omega
    rw [h,Function.iterate_add_apply,ordinary,Slide.add]
    change collatz^[advance x i%2] (advance x i) = 2*tmap (advance x i)
    rcases Nat.mod_two_eq_zero_or_one (advance x i) with hp|hp
    · rw [hp,Function.iterate_zero_apply,tmap,ite_eq_left hp]; omega
    rw [hp,Function.iterate_one,collatz,ite_eq_right (by omega),tmap,ite_eq_right (by omega)]
    omega

theorem completa (hr : r≤1) (hs : clock x i=s+r) (ht : clock y j=t+r)
    (he : advance x i=advance y j) : collatz^[s] x=collatz^[t] y := by
  interval_cases r
  · rw [add_zero] at hs ht
    rw [←hs,←ht,ordinary,ordinary,he]
  rw [penultimo hs,penultimo ht,he]

theorem familia_C (hu : cumple u) (ha : admite h u) (hc : coef h a b) (hd : coef h c d)
    (hs : TempranoC (E h u) u s) (ht : TempranoC (E h u) u t)
    (he : collatz^[s] (a*u+b)=collatz^[t] (c*u+d)) :
    ∃ i ≤ s+1, ∃ j ≤ t+1,
      ∀ v, a*v ≡ a*u [MOD 2^i] → c*v ≡ c*u [MOD 2^j] ∧
        collatz^[s] (a*v+b)=collatz^[t] (c*v+d) := by
  obtain ⟨i,hi⟩ := alinea (a*u+b) s
  obtain ⟨j,hj⟩ := alinea (c*u+d) t
  have h1 := (reserva hu ha hc).hora hs hi
  have h2 := (reserva hu ha hd).hora ht hj
  have h3 : advance (a*u+b) i=advance (c*u+d) j := by
    rw [←ordinary,←ordinary,hi,hj,Nat.add_comm s,Nat.add_comm t,
      Function.iterate_add_apply,Function.iterate_add_apply,he]
  rw [he] at hi
  have hr : extra (collatz^[t] (c*u+d)) ≤ 1 := by unfold extra; split <;> omega
  have hg := aplica hu ha hc hd h1 h2 h3
  refine ⟨i,by unfold clock at hi; omega,j,by unfold clock at hj; omega,fun v hv => ?_⟩
  obtain ⟨hm,hv1,hv2⟩ := misma_cita hg h3 hv
  exact ⟨misma_base hg hv,completa hr (hv1.trans hi) (hv2.trans hj) hm⟩

def RepiteT (u a b c d i j : ℕ) :=
   ∀ v, a*v ≡ a*u [MOD 2^i] → advance (a*v+b) i=advance (c*v+d) j

def RepiteC (u a b c d s t : ℕ) :=
   ∀ v, a*v ≡ a*u [MOD 2^(s+1)] → collatz^[s] (a*v+b)=collatz^[t] (c*v+d)

theorem exacta_T (hu : cumple u) (ha : admite h u) (hc : coef h a b) (hd : coef h c d)
    (hi : Temprano (E h u) u i) (hj : Temprano (E h u) u j) :
    advance (a*u+b) i=advance (c*u+d) j ↔ RepiteT u a b c d i j :=
  ⟨fun he _ hv => familia_T hu ha hc hd hi hj he hv,fun he => he _ Nat.ModEq.rfl⟩

theorem exacta_C (hu : cumple u) (ha : admite h u) (hc : coef h a b) (hd : coef h c d)
    (hs : TempranoC (E h u) u s) (ht : TempranoC (E h u) u t) :
    collatz^[s] (a*u+b)=collatz^[t] (c*u+d) ↔ RepiteC u a b c d s t := by
  refine ⟨fun he v hv => ?_,fun he => he _ Nat.ModEq.rfl⟩
  obtain ⟨i,hi,j,_,hh⟩ := familia_C hu ha hc hd hs ht he
  exact (hh v (hv.of_dvd (pow_dvd_pow 2 hi))).2

end
#print axioms penultimo
#print axioms completa
#print axioms familia_C
#print axioms exacta_T
#print axioms exacta_C
end Escalas
