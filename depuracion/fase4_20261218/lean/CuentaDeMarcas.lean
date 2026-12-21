import SignoDeMarcas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace TramoFinal
open Finset
variable {u v : Pal} {n k a b : ℕ} {h : ℤ} {z : Pal → ℤ} {s : Finset Pal}

def Comun (n k : ℕ) (h : ℤ) (z : Pal → ℤ) (v : Pal) :=
  v.length=n ∧ unos v=k ∧ valor v (z v)=h

theorem unica (hu : Comun n k h z u) (hv : Comun n k h z v)
    (hz : z u = z v) : u=v := by
  obtain ⟨l,w,e⟩ := hu
  obtain ⟨m,r,d⟩ := hv
  apply identifica (l.trans m.symm) (w.trans r.symm)
  rw [valor,w,hz] at e
  rw [valor,r] at d
  exact Int.ofNat_inj.mp (add_left_cancel (e.trans d.symm))

theorem casillas (hu : Comun n k h z u) (hv : Comun n k h z v)
    (ht : aporte u / 3^k = aporte v / 3^k) : u=v := by
  apply unica hu hv
  obtain ⟨_,w,e⟩ := hu
  obtain ⟨_,r,d⟩ := hv
  rw [valor,w] at e
  rw [valor,r] at d
  have eq : (3:ℤ)^k*((z u+1)-(z v+1)) = aporte v-(aporte u:ℤ) := by
    rw [mul_sub]
    omega
  have ht' : (aporte u:ℤ)/3^k=(aporte v:ℤ)/3^k := by exact_mod_cast ht
  have t : 0 < (3:ℤ)^k := by positivity
  have ca := Int.emod_add_mul_ediv (aporte u) ((3:ℤ)^k)
  have cb := Int.emod_add_mul_ediv (aporte v) ((3:ℤ)^k)
  rw [ht'] at ca
  have na := Int.emod_nonneg (aporte u) t.ne'
  have nb := Int.emod_nonneg (aporte v) t.ne'
  have sa := Int.emod_lt_of_pos (aporte u) t
  have sb := Int.emod_lt_of_pos (aporte v) t
  rcases lt_trichotomy (z u) (z v) with e'|e'|e'
  · have := Int.mul_le_mul_of_nonneg_left (show (z u+1)-(z v+1) ≤ -1 by omega) t.le
    rw [mul_neg_one] at this
    omega
  · exact e'
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (z u+1)-(z v+1) by omega) t.le
    rw [mul_one] at this
    omega

theorem cuenta_total (hs : ∀ v ∈ s, Comun n k h z v) :
    s.card ≤ 2^(n-k) := by
  rw [←card_range (2^(n-k))]
  apply card_le_card_of_injOn (fun v => aporte v / 3^k)
  · intro v hv
    obtain ⟨l,w,_⟩ := hs v hv
    have d := largo v
    have e := cota v
    rw [show ceros v=n-k by omega,w] at e
    apply mem_range.mpr
    have f : 0 < 3^k := by positivity
    exact (Nat.div_lt_iff_lt_mul f).mpr (by omega)
  · exact fun u hu v hv => casillas (hs u hu) (hs v hv)

theorem cuenta_positiva (hs : ∀ v ∈ s, Comun n k h z v)
    (hz : ∀ v ∈ s, 0 < z v) : s.card ≤ h.toNat/3^k := by
  rw [←card_range (h.toNat/3^k)]
  apply card_le_card_of_injOn (fun v => (z v-1).toNat)
  · intro v hv
    obtain ⟨l,w,e⟩ := hs v hv
    rw [valor,w,mul_add,mul_one] at e
    have f : 0 < (3:ℤ)^k := by positivity
    have d : (3:ℤ)^k*z v ≤ (h.toNat:ℤ) := by omega
    have a := hz v hv
    have g : 3^k*(z v).toNat ≤ h.toNat := by
      apply Int.ofNat_le.mp
      push_cast
      rwa [Int.toNat_of_nonneg a.le]
    rw [mul_comm] at g
    have b := (Nat.le_div_iff_mul_le (by positivity)).mpr g
    apply mem_range.mpr
    change (z v-1).toNat < _
    omega
  · intro u hu v hv eq
    change (z u-1).toNat = (z v-1).toNat at eq
    have := hz u hu
    have := hz v hv
    exact unica (hs u hu) (hs v hv) (by omega)

theorem cuenta_omite (ha : espera u ≤ a) (hb : 3*ceros u ≤ b)
    (hs : ∀ v ∈ s, Comun n k h z v)
    (hsuf : ∀ v ∈ s, ¬∃ t : Pal, v=t++u)
    (hmarca : ∀ v ∈ s, ∃ p t : Pal,
      v=true::p++t ∧ (marcas a b u).length=t.length ∧
      h=2^(p.length+1)*aporte (marcas a b u)) :
    s.card ≤ h.toNat/3^k := by
  apply cuenta_positiva hs
  intro v hv
  obtain ⟨p,t,rfl,d,rfl⟩ := hmarca v hv
  exact (omite ha hb d (hs _ hv).2.2 (hsuf _ hv)).1

end TramoFinal

#print axioms TramoFinal.cuenta_total
#print axioms TramoFinal.cuenta_positiva
#print axioms TramoFinal.cuenta_omite
