import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Int.Basic

/- g es la ventaja en el número de impares, incluido el desfase inicial.
   El entero d compara las alturas aumentadas en una unidad. -/
namespace VentajaPar

structure Par where
  g : ℤ
  d : ℤ
deriving DecidableEq

def dentro (s : Par) :=
  s.g ≤ 0 → 0 < s.d ∨ s.d ≤ -(2^(-s.g).toNat : ℤ)

def alto (s : Par) := 0 < s.g ∧ 0 < s.d

def uno (s : Par) : Par :=
  if s.d % 2 = 0 then ⟨s.g,3*s.d/2⟩
  else if s.g < 0 then ⟨s.g+1,(s.d+1)/2⟩
  else ⟨s.g+1,(3*s.d+3^(s.g.toNat+1))/2⟩

def cero (s : Par) : Par :=
  if s.d % 2 = 0 then ⟨s.g,(s.d + 3^s.g.toNat - 3^(-s.g).toNat)/2⟩
  else if 0 < s.g then ⟨s.g-1,(s.d-1)/2⟩
  else ⟨s.g-1,(3*s.d-3^((-s.g).toNat+1))/2⟩

theorem sube (s : Par) : s.g ≤ (uno s).g := by
  unfold uno
  split_ifs <;> simp

theorem baja (s : Par) : s.g-1 ≤ (cero s).g := by
  unfold cero
  split_ifs <;> simp

variable {s : Par}

theorem conserva (h : dentro s) : dentro (uno s) := by
  unfold dentro at h ⊢
  unfold uno
  split
  · simp only
    intro a
    have e := h a
    omega
  split
  · rename_i a b
    simp only
    intro _
    have e := h b.le
    have z : (-s.g).toNat = (-(s.g+1)).toNat+1 := by omega
    rw [z,pow_succ] at e
    omega
  · simp only
    omega

theorem sin_bajar (h : alto s) : alto (uno s) := by
  obtain ⟨p,q⟩ := h
  refine ⟨p.trans_le (sube _),?_⟩
  have w := Int.pow_pos (m:=s.g.toNat+1) (by decide : (0:ℤ)<3)
  unfold uno
  split_ifs <;> simp only <;> omega

theorem estacion (h : dentro s) (d : s.d = 0) : 0 < s.g ∧ uno s = s ∧ alto (cero s) := by
  have g : 0 < s.g := by
    by_contra! e
    have a := h e
    have w := Int.pow_pos (m:=(-s.g).toNat) (by decide : (0:ℤ)<2)
    omega
  refine ⟨g,?_,?_⟩
  · cases s with
    | mk a b => simp only at d; subst b; rfl
  · have z : (-s.g).toNat=0 := by omega
    obtain ⟨k,r⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s.g.toNat≠0)
    have w := Int.pow_pos (m:=k) (by decide : (0:ℤ)<3)
    simp only [alto,cero,d,Int.zero_emod,↓reduceIte,z,r,pow_zero,pow_succ]
    omega

#print axioms VentajaPar.conserva
#print axioms VentajaPar.estacion
end VentajaPar
