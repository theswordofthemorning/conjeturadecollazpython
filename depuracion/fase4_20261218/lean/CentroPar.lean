import CostoPar

/- Se puede elegir un origen impar del centro, también cuando el
   visitante originalmente observado era par. -/
namespace RelojPar
open Salidas Reinicios
variable {n v t j L B y a x D z h : ℕ}

theorem impar (hw : 0 < peso 16 a) (s : sitio a B L h z)
    (e : iterar t y = z+2^L*v) :
    ∃ i k u, t+L=i+k ∧ t ≤ i ∧ u%2=1 ∧ sitio a B k h u ∧
       iterar i y = u+2^k*v := by
  induction L generalizing t z with
  | zero =>
    have g := s.2.1
    rw [peso] at g
    omega
  | succ k ih =>
    rcases Nat.mod_two_eq_zero_or_one z with r|r
    · have f : sitio a B k h (T z) := by
        refine ⟨?_,?_,s.2.2⟩
        · have := s.1
          unfold T
          rw [ite_eq_left r]
          omega
        · have d := s.2.1
          rwa [peso,r,zero_add] at d
      have g : iterar (t+1) y = T z+2^k*v := by
        rw [sumar,e,pow_succ',mul_assoc,iterar,iterar]
        unfold T
        split <;> omega
      obtain ⟨i,l,u,j,m,c,p,d⟩ := ih f g
      exact ⟨i,l,u,by omega,by omega,c,p,d⟩
    · exact ⟨t,k+1,z,rfl,le_rfl,r,s,e⟩

theorem necesario (ha : 0 < a) (hw : 11 ≤ peso 16 a) (p : reserva a)
    (e : x=origen a B v) (r : 2^n ∣ iterar 16 x + 1)
    (m : y < x) (q : iterar D y = iterar (16+n) x) :
    ∃ t L h z, 0 < t ∧ D=t+L+n ∧ sitio a B L h z ∧ z%2=1 ∧
      iterar t y=z+2^L*v ∧ h ≤ n ∧ 2^16*3^B ≤ 2^L := by
  obtain ⟨i,k,l,u,hi,d,s,g,b⟩ := sitio_existe ha hw p e r m q
  obtain ⟨t,L,z,f,o,w,c,u'⟩ := impar (by omega) s g
  exact ⟨t,L,l,z,by omega,by omega,c,w,u',b,largo p c⟩

theorem desde (p : reserva a) (s : sitio a B L h z) (i : ℕ) (e : i ≤ L) :
    a ≤ iterar i z := by
  have q : 0 < iterar i z := by
    have m := s.1
    clear e s
    induction i generalizing z with
    | zero => exact m
    | succ i ih => exact ih (by unfold T; split <;> omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  have b := s.2.2
  rw [sumar] at b
  exact (p _ _ _ q b).1

#print axioms impar
#print axioms necesario
#print axioms desde
end RelojPar
