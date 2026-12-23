import CodexBSegmento31483

/- Codex B · Elegir una continuación en los bits aún libres.
   Sirve tanto para los enlaces crecientes como para los decrecientes. -/
namespace CodexBEleccionDeRuta
open CodexBAjusteEnlace (rectangulo)
variable {P Q : ℕ → Prop} {a b c d u v x y k r : ℕ}

def disponible (P : ℕ → Prop) := ∃ k c, ∀ n, n ≡ c [MOD 2^k] → P n
def frecuente (P : ℕ → Prop) := ∃ a b : ℕ, 0<b ∧ ∀ t, P (a+b*t)

theorem entrada (p : disponible P) (l : u<2^d) (h : v<a) (i : Nat.Coprime a 2)
    (q : ∀ t, P (v+a*t) → Q (u+2^d*t)) : disponible Q := by
  obtain ⟨k,c,s⟩ := p
  have g : 0<2^k := by positivity
  obtain ⟨w,_,z,_,e⟩ := rectangulo (i.pow_right k) (by omega) g h (Nat.mod_lt c g)
  refine ⟨d+k,u+2^d*w,fun n f=>?_⟩
  rw [pow_add] at f
  have t := f.of_dvd (dvd_mul_right _ _)
  have r : n%2^d=u := by
    unfold Nat.ModEq at t
    rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l] at t
  have j : u+2^d*(n/2^d)=n := by rw [←r,Nat.mod_add_div]
  have m : n/2^d ≡ w [MOD 2^k] := by
    have p0 := f
    nth_rw 1 [←j] at p0
    exact Nat.ModEq.mul_left_cancel' (by positivity) (p0.add_left_cancel' u)
  rw [←j]
  apply q
  apply s
  have o := (m.mul_left a).add_left v
  rw [e] at o
  exact o.trans (by rw [Nat.ModEq,Nat.add_mul_mod_self_left,Nat.mod_mod])

theorem cada (p : disponible P) (h : Odd b) :
    frecuente (fun n=>P n ∧ n ≡ 0 [MOD b]) := by
  obtain ⟨k,c,f⟩ := p
  have i := (Nat.coprime_two_left.mpr h).pow_left k
  obtain ⟨m,q,r⟩ := Nat.chineseRemainder i c 0
  have u : 0<b := by obtain ⟨t,e⟩ := h;omega
  refine ⟨m,2^k*b,by positivity,fun t=>?_⟩
  constructor
  · apply f
    rw [Nat.ModEq,mul_assoc,Nat.add_mul_mod_self_left]
    exact q
  rw [Nat.ModEq,mul_comm (2^k),mul_assoc,Nat.add_mul_mod_self_left]
  exact r

theorem arbitrario (p : frecuente P) (H : ℕ) : ∃ n, H≤n ∧ P n := by
  obtain ⟨a,b,u,g⟩ := p
  exact ⟨_,by have := Nat.mul_le_mul_right H u;simpa using
    (show H≤a+b*H by omega),g H⟩

end CodexBEleccionDeRuta
#print axioms CodexBEleccionDeRuta.entrada
#print axioms CodexBEleccionDeRuta.cada
#print axioms CodexBEleccionDeRuta.arbitrario
