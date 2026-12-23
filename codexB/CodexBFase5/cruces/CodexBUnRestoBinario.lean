import CodexBDosOrdenesUnPeso

/- Codex B · Dos pendientes, una par y otra impar. Sólo una clase
   binaria de parámetros produce el acuerdo exigido. -/
namespace CodexBUnRestoBinario
variable {a b x y d t L P E : ℕ}
set_option maxHeartbeats 1050000

theorem impar (L P E : ℕ) (l : 0<L) :
    ∃ k, Nat.Coprime k (2^E) ∧ k+2^L ≡ 3^P [MOD 2^E] := by
  let k := 3^P+2^L*(2^E-1)
  refine ⟨k,?_,?_⟩
  · apply Nat.Coprime.pow_right
    apply Nat.coprime_two_right.mpr
    have h := Nat.coprime_two_right.mp ((show Nat.Coprime 3 2 by decide).pow_left P)
    obtain ⟨i,r⟩ := h
    obtain ⟨j,s⟩ := Nat.pow_dvd_pow 2 (show 1≤L from l)
    refine ⟨i+j*(2^E-1),?_⟩
    unfold k
    rw [r,s,pow_one]
    ring
  have h : k+2^L=3^P+2^E*2^L := by
    unfold k
    rw [add_assoc,←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 0<2^E by positivity),mul_comm (2^L)]
  rw [h]
  exact Nat.add_mul_mod_self_left _ _ _

theorem marca (l : 0<L) (P E a b : ℕ) :
    ∃ r<2^E, ∀ t, (a+2^L*t ≡ b+3^P*t [MOD 2^E]) ↔ t ≡ r [MOD 2^E] := by
  obtain ⟨k,h,u⟩ := impar L P E l
  obtain ⟨r,g,e⟩ := CodexBDosOrdenesUnPeso.fija (by positivity : 0<2^E) h b a
  refine ⟨r,g,fun t=>?_⟩
  have f : k*t+b+2^L*t ≡ b+3^P*t [MOD 2^E] := by
    rw [add_comm _ b,add_assoc,←add_mul]
    exact (u.mul_right t).add_left _
  constructor
  · intro v
    have j := (Nat.ModEq.add_right_cancel' _ (v.trans f.symm)).symm.trans e.symm
    exact Nat.ModEq.cancel_left_of_coprime h.symm (Nat.ModEq.add_right_cancel' _ j)
  intro v
  exact ((e.symm.trans ((v.symm.mul_left _).add_right _)).add_right _).trans f

theorem quita (g : 0<d) (e : x ≡ y [MOD d]) (a b E : ℕ) :
    (x+d*a ≡ y+d*b [MOD d*2^E]) ↔ x/d+a ≡ y/d+b [MOD 2^E] := by
  have h : x+d*a=x%d+d*(x/d+a) := by rw [mul_add,←add_assoc,Nat.mod_add_div]
  have j : y+d*b=x%d+d*(y/d+b) := by rw [show x%d=y%d from e,mul_add,←add_assoc,Nat.mod_add_div]
  rw [h,j]
  exact ⟨fun t=>Nat.ModEq.mul_left_cancel' g.ne' (Nat.ModEq.add_left_cancel' _ t),
    fun t=>(t.mul_left' _).add_left _⟩

theorem clase (g : 0<d) (e : x ≡ y [MOD d]) (l : 0<L) (P E : ℕ) :
    ∃ r<2^E, ∀ t, (x+d*(2^L*t) ≡ y+d*(3^P*t) [MOD d*2^E]) ↔ t ≡ r [MOD 2^E] := by
  obtain ⟨r,h,u⟩ := marca l P E (x/d) (y/d)
  exact ⟨r,h,fun t=>(quita g e _ _ E).trans (u t)⟩

end CodexBUnRestoBinario
#print axioms CodexBUnRestoBinario.impar
#print axioms CodexBUnRestoBinario.marca
#print axioms CodexBUnRestoBinario.quita
#print axioms CodexBUnRestoBinario.clase
