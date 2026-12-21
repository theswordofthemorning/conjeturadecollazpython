import PrepararPar

/- Interpretación de un estado abstracto por dos sitios del mismo corte,
   con cualquier ventaja inicial entera. -/
namespace VentajaPar
open Salidas

def A (x : ℕ) : ℤ := (x:ℤ)+1
def potencia (g : ℤ) : ℤ := 3^g.toNat
def diferencia (g : ℤ) (x y : ℕ) := potencia g*A y - potencia (-g)*A x
def fisico (g : ℤ) (x y : ℕ) : Par := ⟨g,diferencia g x y⟩

variable {x y : ℕ} {g : ℤ}

theorem paridad (g : ℤ) (x y : ℕ) :
    (diferencia g x y) % 2 = 0 ↔ x%2=y%2 := by
  have o (z : ℤ) : potencia z % 2 = 1 := by
    unfold potencia
    generalize z.toNat=m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ,Int.mul_emod,ih]
      decide
  rw [diferencia,Int.sub_emod,Int.mul_emod,Int.mul_emod (potencia (-g)),o,o,
    one_mul,one_mul]
  unfold A
  omega

theorem par (h : x%2=0) : 2*A (T x)=A x+1 := by
  unfold A T
  split <;> omega

theorem impar (h : x%2=1) : 2*A (T x)=3*A x := by
  unfold A T
  split <;> omega

theorem base (h : g≤0) : potencia g = 1 := by
  rw [potencia,show g.toNat=0 by omega,pow_zero]

theorem mas (h : 0≤g) : potencia (g+1)=3*potencia g := by
  unfold potencia
  rw [show (g+1).toNat=g.toNat+1 by omega,pow_succ']

theorem transicion1 (h : x%2=1) (g : ℤ) (y : ℕ) :
    uno (fisico g x y) = fisico (g+1-(y%2:ℕ)) (T x) (T y) := by
  have e := impar h
  have v := paridad g x y
  rcases Nat.mod_two_eq_zero_or_one y with u|u
  · have d := par u
    have l : diferencia g x y % 2 ≠ 0 := by omega
    simp only [uno,fisico,l,↓reduceIte,u,Nat.cast_zero,sub_zero]
    split_ifs with b
    · have t : 2*diferencia (g+1) (T x) (T y) = diferencia g x y + 1 := by
        have q : potencia (-g)=3*potencia (-(g+1)) := by
          have f := mas (g:=-(g+1)) (by omega)
          rwa [show -(g+1)+1 = -g by omega] at f
        rw [diferencia,diferencia,base (by omega : g+1≤0),base b.le,q]
        linear_combination d - potencia (-(g+1))*e
      simp only [b,↓reduceIte]
      congr 1
      omega
    · have t : 2*diferencia (g+1) (T x) (T y) =
          3*diferencia g x y + 3^(g.toNat+1) := by
        have q : 3^(g.toNat+1)=3*potencia g := by rw [potencia,pow_succ']
        rw [diferencia,diferencia,base (by omega : -(g+1)≤0),
            base (by omega : -g≤0),mas (by omega : 0≤g),q]
        linear_combination 3*potencia g*d - e
      simp only [b,↓reduceIte]
      congr 1
      omega
  · have d := impar u
    have l := v.mpr (h.trans u.symm)
    have t : 2*diferencia g (T x) (T y)=3*diferencia g x y := by
      unfold diferencia
      linear_combination potencia g*d - potencia (-g)*e
    simp only [uno,fisico,l,↓reduceIte,u,Nat.cast_one,add_sub_cancel_right]
    congr 1
    omega

theorem transicion0 (h : x%2=0) (g : ℤ) (y : ℕ) :
    cero (fisico g x y) = fisico (g-(y%2:ℕ)) (T x) (T y) := by
  have e := par h
  have v := paridad g x y
  rcases Nat.mod_two_eq_zero_or_one y with u|u
  · have d := par u
    have l := v.mpr (h.trans u.symm)
    have t : 2*diferencia g (T x) (T y) =
        diferencia g x y + 3^g.toNat - 3^(-g).toNat := by
      change _ = diferencia g x y + potencia g - potencia (-g)
      unfold diferencia
      linear_combination potencia g*d - potencia (-g)*e
    simp only [cero,fisico,l,↓reduceIte,u,Nat.cast_zero,sub_zero]
    congr 1
    omega
  · have d := impar u
    have l : diferencia g x y % 2 ≠ 0 := by omega
    simp only [cero,fisico,l,↓reduceIte,u,Nat.cast_one]
    split_ifs with b
    · have t : 2*diferencia (g-1) (T x) (T y) = diferencia g x y - 1 := by
        have q : potencia g=3*potencia (g-1) := by
          have f := mas (g:=g-1) (by omega)
          rwa [sub_add_cancel] at f
        rw [diferencia,diferencia,base (by omega : -(g-1)≤0),
          base (by omega : -g≤0),q]
        linear_combination potencia (g-1)*d - e
      simp only [b,↓reduceIte]
      congr 1
      omega
    · have t : 2*diferencia (g-1) (T x) (T y) =
          3*diferencia g x y - 3^((-g).toNat+1) := by
        have q : 3^((-g).toNat+1)=3*potencia (-g) := by rw [potencia,pow_succ']
        rw [diferencia,diferencia,base (by omega : g-1≤0),base (by omega : g≤0),
          show -(g-1)= -g+1 by omega,mas (by omega : 0 ≤ -g),q]
        linear_combination d - 3*potencia (-g)*e
      simp only [b,↓reduceIte]
      congr 1
      omega

#print axioms transicion1
#print axioms transicion0
end VentajaPar
