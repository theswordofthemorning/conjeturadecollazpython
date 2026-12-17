/- Exactamente dos clases módulo el producto. Se cuenta X=s+1. -/
import PalabraUnitaria
namespace PeriodoUnitario
open PalabraUnitaria ClasesUnitarias AritmeticaUnitaria

theorem resta {x y k : Nat} (h : x≤y) :
    x%k=y%k ↔ k ∣ y-x := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  constructor
  · intro p
    obtain ⟨a,b,u⟩ := Nat.mod_eq_mod_iff.mp p
    rw [show z=a*k-b*k by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  rintro ⟨a,rfl⟩
  rw [Nat.add_mul_mod_self_left]

theorem producto (j k x y : Nat) :
    x%(2^j*3^k)=y%(2^j*3^k) ↔ x%2^j=y%2^j ∧ x%3^k=y%3^k := by
  constructor
  · intro e
    constructor
    · have z := congrArg (· % 2^j) e
      simp only [Nat.mod_mul_right_mod] at z
      exact z
    have z := congrArg (· % 3^k) e
    simp only [Nat.mod_mul_left_mod] at z
    exact z
  rintro ⟨p,q⟩
  rcases Nat.le_total x y with h|h
  · exact (resta h).mpr ((dosTres j k).mul_dvd_of_dvd_of_dvd
      ((resta h).mp p) ((resta h).mp q))
  exact ((resta h).mpr ((dosTres j k).mul_dvd_of_dvd_of_dvd
      ((resta h).mp p.symm) ((resta h).mp q.symm))).symm

theorem combinar (j k u v : Nat) :
    ∃ z, z%2^j=u%2^j ∧ z%3^k=v%3^k := by
  have b := Nat.le_mul_of_pos_left u (Nat.pow_pos (n:=k) (by decide : 0<3))
  obtain ⟨x,h⟩ := ternaria j (v+3^k*u-u) k
  have e := (h x).mpr rfl
  refine ⟨u+2^j*x,Nat.add_mul_mod_self_left _ _ _,?_⟩
  rw [Nat.add_mod,e,← Nat.add_mod,show u+(v+3^k*u-u)=v+3^k*u by omega,
      Nat.add_mul_mod_self_left]

def periodo (i : List Nat) (r : Nat) (d : List Nat) :=
  2^(bits r d)*3^(trits i)

theorem dos {i d : List Nat} {r : Nat} (a : Valida i) (b : Valida (r::d)) :
    ∃ p q, p%periodo i r d≠q%periodo i r d ∧ ∀ X, 0<X →
      (Palabra i r d X ↔ X%periodo i r d=p%periodo i r d ∨
        X%periodo i r d=q%periodo i r d) := by
  obtain ⟨u,v,w,e,h⟩ := dosClases a b
  obtain ⟨p,f,g⟩ := combinar (bits r d) (trits i) u v
  obtain ⟨q,j,k⟩ := combinar (bits r d) (trits i) u w
  refine ⟨p,q,?_,fun X t => ?_⟩
  · intro z
    have := ((producto (bits r d) (trits i) p q).mp z).2
    exact e (g.symm.trans (this.trans k))
  rw [h _ t,periodo,producto,producto,f,g,j,k]
  exact and_or_left

end PeriodoUnitario
#print axioms PeriodoUnitario.combinar
#print axioms PeriodoUnitario.dos
